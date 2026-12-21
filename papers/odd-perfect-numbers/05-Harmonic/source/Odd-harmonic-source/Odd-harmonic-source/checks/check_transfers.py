"""Exact finite checks of the transfer identities in the draft.
Requires Python 3.10+ and SymPy. These are synthetic cases, not claims
about harmonic numbers, extremal configurations or the truth of abc.
"""
from math import gcd, prod
from collections import defaultdict, Counter
from itertools import combinations
from sympy import symbols, resultant, primerange, factorint

def verify(ok):
    if not ok:
        raise ArithmeticError("check failed")

def val(x, p):
    n=0
    while x%p==0:
        n+=1
        x//=p
    return n

def sigma(p, a):
    return (p**(a+1)-1)//(p-1)

X, z, d0 = symbols("X z d")
res={}
for a in (2,4):
    f=sum(X**j for j in range(a+1))+d0
    for k in range(1,a+1):
        res[a,k]=resultant(z*X**k-1,f,X)

p_list=list(primerange(3,160))
pool=defaultdict(list)
for r in primerange(3,4000):
    for v in (2,4,6,8):
        s=sigma(r,v)
        for p in p_list:
            if s%p==0:
                k=val(s,p)
                pool[p].append((r,v,k,s//p**k))

counts=Counter()
checked=set()
def case(p,a,P,rows):
    key=(p,a,P,tuple(sorted(rows)))
    if key in checked:
        return
    checked.add(key)
    A=prod(r**v for r,v,k,m in rows)
    sigA=prod(m*p**k for r,v,k,m in rows)
    n=P*p**a*A
    sig=(P+1)*sigma(p,a)*sigA
    g=gcd(n,sig)
    U,D=sig//g,n//g
    d=sigma(p,a)//P
    t=val(P+1,p)
    b=a-t
    verify(b>=0 and sum(r[2] for r in rows)==b and (U*D)%p!=0)
    e=D*sigA//p**b
    verify(e==D*prod(row[3] for row in rows))
    verify(U*A*p**t==e*d*(P+1) and 2*d>=p**t)
    u=p**(b+1)
    v0=((p-1)*d-1)//p**t
    w=u+v0
    verify(v0>0 and w*p**t==(p-1)*d*(P+1))
    verify(gcd(u,v0)==1 and e*w==(p-1)*U*A)
    verify(prod(r**(v-2) for r,v,k,m in rows)*prod(row[0] for row in rows)**2==A)
    counts['identity sets']+=1
    counts['a='+str(a)]+=1
    if t:
        counts['positive t']+=1
    if a>4 or t:
        return
    verify(U*A==e*(sigma(p,a)+d))
    for r,v,k,m in rows:
        for coef,mod in [(m,r),((1-r)*m,r**v)]:
            R=int(res[a,k].subs({z:coef,d0:d}))
            verify(0<abs(R)<=abs(coef)**a*(a+1+d)**k)
            verify(e*R%mod==0)
            if e%r and coef==m:
                verify(R%r==0)
            counts['resultant congruences']+=1
    if a==4:
        high=sum(k for r,v,k,m in rows if v>=4)
        counts['fourth-power sets with Q^2 saving' if high>=2 or any(v>=6 for r,v,k,m in rows) else 'fourth-power sets with J>=3']+=1

# Use distinct prime bases, taking the first few examples of each v,k.
# The identities do not require P to be largest or U to be small.
for p in p_list:
    seen=Counter()
    data=[]
    for row in pool[p]:
        _,v,k,_=row
        if seen[v,k]<6:
            seen[v,k]+=1
            data.append(row)
    for a in (2,4,6,8):
        for P in sorted(map(int,factorint(sigma(p,a)))):
            t=val(P+1,p)
            valid=[q for q in data if q[0]!=P and q[2]<=a-t]
            take=0
            for L in range(min(len(valid),a-t)+1):
                if L>4 and a>4:
                    # Also try the case of a-t copies of valuation one.
                    if L!=a-t:
                        continue
                    simple=[row for row in valid if row[2]==1]
                    if len(set(row[0] for row in simple))>=L:
                        unique={row[0]:row for row in simple}
                        case(p,a,P,list(unique.values())[:L])
                    break
                for group in combinations(valid,L):
                    if sum(q[2] for q in group)!=a-t or len(set(q[0] for q in group))<L:
                        continue
                    case(p,a,P,group)
                    take+=1
                    if take>=12:
                        break
                if take>=12:
                    break
            if a==4 and t==0:
                sq=[row for row in valid if row[1]==2 and row[2]==1]
                if len(sq)>=4:
                    case(p,a,P,sq[:4])
for label,tally in sorted(counts.items()):
    print(label,tally)
verify(counts['fourth-power sets with J>=3'] and counts['positive t'] and counts['a=8'])

# Check numerical exponents separately. The dependence on delta and
# the large-exponent slope in Section 4 are affine.
from fractions import Fraction as F
verify(F(19,6)-F(5,202)==F(952,303))
for delta in (F(0),F(1,100)):
    theta=F(1,6)-F(5,2)*delta
    verify(6-4-14*delta>6*theta and 1-2*delta>theta)
    verify(F(1,3)>=2*theta and F(2,3)-10*delta==theta*4)
for J in (3,4):
    for J0 in range(J+1):
        verify(max(F(1,4),F(J0,2))+F(J-J0,7)>F(2,3))
print('rational exponent checks passed')
