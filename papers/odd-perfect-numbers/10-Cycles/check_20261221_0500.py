"""Exact checks for the follow-up. Requires grid.log from grid_20261221_0500.cpp."""
from fractions import Fraction as F
from math import factorial,isqrt
from bisect import bisect_right
from pathlib import Path
if not __debug__:raise RuntimeError("assertions required")
def up(a,b):return (a+b-1)//b
def exp_lower(n):return sum(F(n**i,factorial(i)) for i in range(140))
Y=10**11
Z=125*10**21
M=10**6
q=173917
C=F(39,19)
D=10**15
S=10**16
# Imported upper bounds from the 04:00 proof, see results.log there.
base=F(199301607941+1895016831740,10**14)
lower=sum(F(1,j*4**j) for j in range(1,11))
assert lower>F(28768204,10**8)
J=26500
g={1:[],3:[],0:[]}
for row in Path('grid.log').read_text().splitlines():
    d,j,m=map(int,row.split())
    assert j==len(g[d]) and (j==0 or g[d][-1]<=m) and m>=D
    g[d].append(m)
assert all(len(a)==J+1 for a in g.values())
# upper enclosures for powers used as sieve levels
u=[]
b=D
for i in range(J+1):
    u.append(up(b,D))
    b=up(1001*b,1000)
def integrate():
    x=Y
    v={1:0,3:0}
    steps=0
    while x<Z:
        y=min(Z,x+x//10000)
        j=bisect_right(u,isqrt((y-Y)//80))-1
        assert 0<j<=J and 80*u[j]**2<=y-Y
        size=up(y-Y,6)+u[j]**2+1
        for d in (1,3):
            cnt=2*u[j]+up(size*D*(q-3),g[d][j]*(q-7))
            v[d]+=up(cnt*(y-x)*S,x*y)
        x=y
        steps+=1
    print('steps, final index and level',steps,j,u[j])
    return F(v[1],S),F(v[3],S)
v,w=integrate()
# progression cost up to Z for q dividing B(p), and capped part for q dividing B(K(p))
assert exp_lower(40)>Z//M
front=(1+C)*(2*(F(1,M)+F(40,6*q))+4*(F(1,Z)+F(1,6*q)))
# infinite tail per progression
assert (F(11,4)**52<Z and sum(F(1,factorial(i)) for i in range(8))+F(2,factorial(8))<F(11,4))
assert Z**2>=(2*10**4)**10 # floor(sqrt(t)/1e4) >= t^0.3
assert F(q-3,q*36)>=F(1,37)
assert F(1,6*q)+F(2,Z)+F(1,10**8)<F(1,10**6)
ray=F(6,10**4*isqrt(Z))+F(37*100,9*10**6*52)
qcost=front+6*(1+C)*ray
# cost of l <= p^(3/4) in B(K(p)), using at most two sources per class
z4=isqrt(isqrt(Z))
rough=8*(1+C)/z4
small=C*10**17/Z
# collision bound, count at most 1 per pair with a given smaller input
coll=F(4,10**17)*C
gap=lower-base-v-C*w-qcost-rough-small-coll
def units(r):return up(r.numerator*S,r.denominator)
for key,r in [('base',base),('I1',v),('I3',w),('q all',qcost),('rough',rough),('small',small),('collision',coll)]:
    print(key,units(r),'upper / 10^16')
print('gap lower /10^16',int(S*gap))
print('output count lower',int(gap*Z/C))
print('k lower',int(gap/(C/(2*Z)+2*C/10**32)))
assert gap>F(374,100000)
assert gap*Z/C>227*10**18
assert gap/(C/(2*Z)+2*C/10**32)>455*10**18
assert (10**17)**2>3*10**32
# New exponent-50 consequence
T=3**50
assert exp_lower(56)>T
assert F(11,4)**22*T*3<10**34
assert g[0][22000]>=37*D
level=u[22000]
assert F(q-3,q)*37>36
neg=F(T,216)+56*(3*level+F(level**2+2,36))
pos=227*10**18*22
assert pos-neg>10**21
assert F(5,4)**50<q and F(5,4)**20>21 and F(22,21)<F(5,4)
assert 2**400>10**16*F(63,2)**50
print('level, negative log upper ceiling, positive log lower',level,up(neg.numerator,neg.denominator),pos)
print('all exact inequalities passed')
