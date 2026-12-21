"""Check local obstructions, log bounds, count and denominator consequences.
The two C++ programs supply the finite prime sets and reciprocal sums.
"""
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def B(p):return p*p+p+1
def I(p,e):return F(p**(e+1)-1,p**e*(p-1))
chain=[7,19,127,5419,31,331,7]
assert all(prime(p) and p%4==3 for p in chain)
assert all(B(p)%r==0 for p,r in zip(chain,chain[1:]))
arrows=[(5419,1009),(1009,37),(1009,9181),(37,67),(9181,13)]
assert all(prime(r) and B(p)%r==0 for p,r in arrows)
assert (1009+1)%10==0 and I(3,2)*I(5,2)*I(7,2)>2
for q,extra in [(9181,67),(37,13)]:
    # When 9181 is nonspecial, use only exponent one at 37,13 and 9181.
    lower=I(3,6)*prod(I(p,2) for p in chain[:-1]+[1009])
    lower*=prod(I(p,1 if (q==37 or p==q) else 2) for p in [37,9181,extra])
    print('7 obstruction',extra,lower)
    assert lower>2
assert (13+1)//2==7
path=[97,3169,3348577,3737657091169,181,79,7]
assert max(path)<4*10**12
assert all(prime(p) and p%3==1 for p in path)
assert all(B(p)%r==0 for p,r in zip(path,path[1:]))
assert (10**7-1)**2+10**7<10**14
P=Path('prefix.log').read_text().splitlines()
assert P[0].endswith('small 2854 3530000414996')
assert P[1]=='Y 100000000000 candidates 526472480 mass 7654833425395'
rows={}
for line in Path('active.log').read_text().splitlines():
    if line.startswith('M '):M=int(line.split()[1])
    else:
        y,n,*_,s=map(int,line.split())
        rows[M,y]=(n,F(s,10**15))
def check(Y,count,mass,ratio,tail,total):
    z=1-1/ratio
    # lower bound for log(ratio) using 20 positive terms
    gap=sum(z**j/j for j in range(1,21))-mass
    minimum=int(Y*gap)+1
    print('Y, tail minimum, total minimum, exponent',Y,minimum,minimum+count,49*total//100)
    assert Y*gap>tail and Y*gap+count>total
    assert total>=15000000 and 49*total%100==0
check(10**11,526472480+2854,F(3530000414996+7654833425395,10**14),F(64,51),11520000000,12047000000)
check(2*10**9,*rows[2000000,2*10**9],F(16,15),3654000,15468000)
check(2*10**10,*rows[10000000,2*10**10],F(16,15),204446000,299866000)
check(2*10**10,*rows[10000000,2*10**10],F(10,9),1020886000,1116306000)
# D < 3x/2, x>=5, thus D<x^(4/3).
assert F(3,2)**3<5
# x >= 10^10, x^(k/2-1)/(1.5*x)^(.49k) minimized at endpoint
assert F(3,2)**49 * 10<10**10 and 15000000//100-10>16
# x < 10^10, H >= (2*(k-2)/3)^(k-2)
assert 2*(15000000-2)>3*10**6 and 6*(15000000-2)>16+F(11,2)*15000000
# Cross-check the polynomial discriminants and the local overlap in the Gemini note
def disc(a,b,c,d):
    # determinant of multiplication by f' modulo monic quartic f
    import itertools
    v=[c,2*b,3*a,4]
    rows=[]
    for _ in range(4):
        rows.append(v)
        v=[x-y*v[-1] for x,y in zip([0]+v[:3],[d,c,b,a])]
    return sum((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))*prod(rows[i][perm[i]] for i in range(4)) for perm in itertools.permutations(range(4)))
assert disc(2,4,3,3)==333 and disc(-2,0,1,1)==189
for l in range(5,2001,2):
    if not prime(l):continue
    for d in [1,3]:
        n=sum(p*B(p)*(B(p)**2+d*B(p)+d*d)%l==0 for p in range(l))
        r=sum(((p**4+2*p**3+4*p*p+3*p+3) if d==1 else (p**4-2*p**3+p+1))%l==0 for p in range(l))
        assert n==1+2*(l%3==1)+r-(l==13 and d==3)
print('All arithmetic checks passed')
