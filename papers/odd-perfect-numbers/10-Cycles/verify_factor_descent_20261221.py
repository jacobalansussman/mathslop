"""Python 3.10+ standard library, exact finite tests only. No optimization."""
from math import isqrt, gcd, prod
from itertools import product
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Run without -O")

def prime(x):
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))

def val(x,p):
    assert x>0
    t=0
    while x%p==0:
        t+=1
        x//=p
    return t

def factors(x):
    # Strip off powers of two. Return odd prime factors with multiplicities.
    while x%2==0:
        x//=2
    out=[]
    d=3
    while d*d<=x:
        while x%d==0:
            out.append(d)
            x//=d
        d+=2
    if x>1:
        out.append(x)
    return out

def divisors(odd_factors):
    bases=sorted(set(odd_factors))
    for exps in product(*(range(odd_factors.count(p)+1) for p in bases)):
        yield prod(p**e for p,e in zip(bases,exps))

def actual():
    pairs=cases=minus=plus=cubic=at_quarter=group=0
    for p in range(3,60,2):
        if not prime(p):
            continue
        for n in range(1,39):
            if p**n>10**14: break
            pairs+=1
            V=p**n-1
            fs=factors(V)
            assert prod(fs)*2**val(V,2)==V
            assert all(prime(q) for q in fs)
            divs=list(divisors(fs))
            assert len(set(divs))==prod(1+fs.count(q) for q in set(fs))
            assert all(V%d==0 and d%2 for d in divs)
            r=n//4+1
            X=p**r
            hits=[]
            for Q in divs:
                if Q==1: continue
                cases+=1
                for sign in (-1,1):
                    t=val(Q-sign,p)
                    if t==0: continue
                    minus+=int(sign==-1)
                    plus+=int(sign==1)
                    if 4*t==n:
                        at_quarter+=1
                    if 4*t>n:
                        hits.append(Q)
                        assert sign==1 and n==3*t and Q==p**(2*t)+p**t+1
                        cubic+=1
                    if sign==-1:
                        c=(Q+1)//p**t
                        b,s=divmod(n,t)
                        assert (c**b-p**s)%Q==0 and c**(b-1)>p**t
                        if Q%4==1 and n%2 and 5*t>n-1:
                            R=c//2
                            assert R>=3 and R**20>p**(3*t)
            assert len(hits)==int(n%3==0)
            for d in range(1,11):
                eligible=sum(pow(q,d,X) in (1,X-1) for q in fs)
                assert eligible<=(2 if n%3==0 else 1)*d-1
                group+=1
    print("prime/exponent pairs",pairs,"nontrivial odd divisors",cases)
    print("minus incidences",minus,"plus incidences",plus,"exceptional cubic",cubic)
    print("4t=n incidences (including even n)",at_quarter,"subgroup tests",group)
    assert 26%13==0 and val(13-1,3)==1
    assert 121%11==0 and val(11+1,3)==1 and 11%4==3
    assert (19**5-1)//18%151==0 and val(151+1,19)==1
    assert prime(73) and 73%4==1 and 74==2*37
    assert (37**9-1)//36%73==0 and val(74,37)==1
    print("controls: plus 3,3,13; minus 3,5,11 and 19,5,151; sole exit 37,9,73")

def recurrence():
    count=0
    for p in range(3,44,2):
        if not prime(p): continue
        for z in (p,p**2,p**3):
            A=2+z
            U=[0,1]
            for i in range(1,6*p):
                U.append(A*U[-1]-U[-2])
            for i in range(1,len(U)):
                assert (U[i]-i)%p==0
                if i%p==0:
                    assert U[i]%U[p]==0
                if i+1<len(U):
                    assert U[i]**2+U[i+1]**2-A*U[i]*U[i+1]==1
                count+=1
            h=p//2
            left,right=U[h+1]-U[h],U[h+1]+U[h]
            assert 1<left<right and left*right==U[p] and gcd(left,right)<=2
    print("recurrence index checks",count)

def hitting():
    # Exact control of the final move after any number of excursions.
    # Artificial stochastic examples, not odd perfect candidates.
    loops=0
    for r in (F(1,2),F(7,9),F(4,5)):
        for u in (F(1,5),F(1,4)):
            # q->p. p->q with u, to z otherwise. z->q with v, to p otherwise.
            v=(r-u)/(1-u)
            assert 0<v<1
            a=b=F(0)
            for i in range(30):
                a+=u*((1-u)*(1-v))**i
                b+=(1-u)*v*((1-u)*(1-v))**i
            assert a/(a+b)==u/r and a+b==1-(1-r)**30
            # Artificial incoming heights h and excess at p,z; root set by balance.
            hp,hz=F(5),F(3)
            lz=hp*(1-u)-hz
            hq=F(9,2)
            lp=hq+hz*(1-v)-hp
            assert lp>0 and lz>0 and hp*r==hq-lp-lz*(1-v)
            loops+=1
    print("abstract first-hit controls",loops)
    assert [q for q in range(5,32,4) if prime(q)]==[5,13,17,29]
    for q,k in [(5,2),(13,6),(17,4),(29,14)]:
        assert pow(2,k,q)==q-1
    print("small sole-exit exclusions ok")
if __name__=="__main__":
    actual()
    recurrence()
    hitting()
