"""Exact integer tests of all cells for the reciprocal charge inequality."""
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
N=240
L=12
H=N*L
D=100000
rows=[list(map(int,s.split())) for s in Path(__file__).with_name('charges_20261221_0400.txt').read_text().splitlines()]
assert len(rows)==H and all(len(row)==2 for row in rows)
W={1:[r[1] for r in rows],3:[r[0] for r in rows]}
res={1:2,3:1}
for d in (1,3):
    cost=2*(195 if d==3 else 95)*N*D//100
    assert 33*L*N*D//100>=cost
    assert all(33*D//100<=c<=167*D//100 for c in W[d])
    pairs=sources=0
    for i in range(H):
        for e in (1,3):
            for k in range(1,2*L+1):
                if k%2:
                    if (res[d]+res[e]+1-k)%3:continue
                    j=k*N-1-i
                else:
                    if (res[e]-res[d]-k)%3:continue
                    j=i+k*N
                if 0<=j<H:
                    pairs+=1
                    assert W[d][i]+W[e][j]<=2*D
        # ij < dN^2 and (i+1)(j+1) >= dN^2
        for j in range((d*N*N-1)//(i+1),H if not i else min(H,1+(d*N*N-1)//i)):
            sources+=1
            assert i*W[d][i]+j*W[d][j]>=cost,(d,i,j)
    print(d,'target constraints',pairs,'source constraints',sources)
print('All weight checks passed.')

from fractions import Fraction as Q
import json,base64,zlib
from math import isqrt, factorial
from bisect import bisect_right
def up(a,b):
    return (a+b-1)//b

M=10**6
Y=10**11
Z=8*10**20
K=225*10**16
S=10**14
C=Q(39,19)
qmin=173917
def F(p):return p*p+p+1

# Extra forced paths and primality certificates, checked without factorization libraries
ok=bytearray([1])*(M+1)
ok[0]=ok[1]=0
for p in range(2,isqrt(M)+1):
    if ok[p]:
        for t in range(p*p,M+1,p):ok[t]=0
proofs,blocks,paths=json.loads(zlib.decompress(base64.b64decode(
    Path('chains_20261221_0400.txt').read_text())))
proved=set()
def prime(x):
    return (2<=x<=M and ok[x]) or x in proved
for x,record in proofs.items():
    x=int(x)
    b,*ps=record
    assert x>M and 1<b<x and pow(b,x-1,x)==1
    n=x-1
    for r in ps:
        assert prime(r) and n%r==0 and pow(b,(x-1)//r,x)!=1
        while n%r==0:n//=r
    assert n==1
    proved.add(x)
def check(path):
    assert path[-1]==7 and all(p>3 and prime(p) for p in path)
    assert all(F(p)%l==0 for p,l in zip(path,path[1:]))
for s,path in blocks.items():
    t=int(s)
    assert prime(t) and t%12==1 and (t+1)%(2*path[0])==0 and t not in path
    check(path)
for s,path in paths.items():
    assert int(s)==path[0]
    check(path)
    assert all(p%12!=1 or str(p) in blocks for p in path)
chain=[7,19,127,5419,31,331,7]
check(chain)
assert all(p%4==3 for p in chain)
assert all(prime(p) for p in [1009,37,9181,67])
assert F(5419)%1009==0 and (1009+1)%10==0
assert F(3)*F(5)*F(7)>2*(3*5*7)**2
assert F(1009)%(37*9181)==0 and F(9181)%49==0
assert F(37)%(7*67)==0 and F(67)%49==0
surv=set()
mass={}
for line in Path('finite.log').read_text().splitlines():
    w=line.split()
    if w[0]=='p':surv.add(int(w[1]))
    if w[0]=='large':mass[int(w[1])]=int(w[3])
assert len(surv)==2854 and set(map(int,paths))<=surv
A=surv-set(map(int,paths))
assert len(A)==232 and min(A)==4297 and min(A)**2>M
admissible=sorted(t for t in A if t%12==1 and (t+1)//2 in A)
assert admissible==[173917,419701,663097]
print('prime proofs, paths, remaining, special through M',len(proofs),len(paths),len(A),admissible)
# Upper cost of treating all small primes as uncharged sources.
small=sum((1 if p%3==2 else C)*Q(1,p-1) for p in A)
# Error converting target reciprocals and source logs to shifted reciprocals.
err=sum(Q(2,(p-1)**2) for p in A)+Q(2,M-1)
# Exceptional squares with r<=M
for r in A:
    p=isqrt(3*r*r)
    assert F(p)!=3*r*r
# K=p^2+p+1 or K=(p^2+p+1)/3. For d=3 and r>M square tail <=2/M.
base=small+(1+Q(20,19))*err+Q(1,qmin-1)+C*Q(2,M)
middle=(mass[1]+C*mass[3])/S
assert sum(Q(35**i,factorial(i)) for i in range(70))>Z//M
exception=(1+C)*2*(Q(1,M)+Q(35,6*qmin))
endpoint=((1+C)*K+42*C)/Z+4*C*Q(1,19)**21*Q(19,18)
def show(x):return up(x.numerator*S,x.denominator)
print('base, middle, q exception, endpoint in units 1e-14',*[show(x) for x in [base,middle,exception,endpoint]])
def rho(p,d):
    return sum(x*F(x)*(F(x)**2+d*F(x)+d*d)%p==0 for x in range(p))
assert (rho(37,1),rho(7,3),rho(13,3))==(6,4,4)
G={1:{},3:{}}
for line in Path('g.log').read_text().splitlines():
    d,u,g=map(int,line.split())
    G[d][u]=g
assert [G[d][500000] for d in (1,3)]==[32490827450967936,36737536272772704]
def integral(d):
    a=sorted(G[d])
    x=Y
    v=0
    while x<Z:
        y=min(Z,x+x//2000)
        u=a[bisect_right(a,isqrt((y-Y)//150))-1]
        assert 100<=u<=10**8 and u*u*150<=y-Y
        size=up(y-Y,6)+2*u*u
        cnt=2*u+up(size*10**15*(qmin-3),G[d][u]*(qmin-7))
        v+=up(cnt*(y-x)*S,x*y)
        x=y
    return Q(v,S)
v,w=integral(1),integral(3)
total=base+middle+exception+endpoint+v+C*w
lower=sum(Q(1,j*4**j) for j in range(1,11))
print('integrals, total upper, log(4/3) lower in units 1e-14',show(v),show(w),show(total),int(S*lower))
assert total<lower

# Product of split ordinary primes, for the conditional denominator corollary.
from math import prod
wheel=[p for p in range(5,158) if prime(p)]
density=prod(Q(p-1,p) for p in wheel)/6
J=10**15
assert density*16+Q(2**len(wheel),J)<1
assert sum(Q(1,factorial(i)) for i in range(8))+Q(2,factorial(8))<Q(11,4)
assert Q(16*K*4,11*3**40)>Q(107,100)
assert Q(107,100)**20>3 and 16<Q(6)*3 and K>40*J
assert Q(5,4)**20>21 and Q(22,21)<Q(5,4) and Q(5,4)**40<qmin
assert Q(63,2)**40<10**60 and 3**200>10**60*10**16 and J>200
print('conditional denominator exponent 40 checks passed')
