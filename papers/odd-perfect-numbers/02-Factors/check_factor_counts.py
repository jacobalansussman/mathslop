"""Check the two identities exactly and test local lemmas on actual primes.

Usage: python3 check_factor_counts.py 1000000
Requires sympy. This is not formal verification. The link check uses all
prime sources in a finite interval and direct tests on individual factors.
"""
from collections import defaultdict, Counter
from sys import argv
from sympy import symbols, expand, factorint, primerange

def identities():
    x,y,z,u,v,w,t,b,g,e,f = symbols("x y z u v w t b g e f")
    s=x+y+z+u+v+w+t
    R=y+u+w
    n=1+b+R
    c=e+g+2*R
    A=n-x-y-z
    C=c-(x+y+2*z+2*u+3*v+3*w+4*t)
    L=(2*c-8*x-4*y+4*R+6+4*A+g-4*b+e-1
       -(y+2*z+2*v+5*u-2*A))
    om=2*s+g+e+f
    assert expand(29*om-78*(2+s+b)+147-(
        6*C+L+20*(g-4*b)+29*(f-R)+20*(e-1)+4*t+w))==0
    assert expand((29*om-78*(1+s+b)+69-(
        6*C+L+20*(g-4*b)+20*(e-1)+4*t)).subs({f:0,y:0,u:0,w:0}))==0
    print("Exact polynomial checks passed.")
def F(p):
    return p*p+p+1

def verify(prs,show=True):
    Ys={row[-1][-1]:row[1] for row in prs if row[0]=='y'}
    hist=Counter()
    linked=defaultdict(list)
    weights={}
    redirects=set()
    examples={}
    for cat,p,factors in prs:
        if cat=='v':
            continue
        r=factors[-1]
        if cat=='z' and r in Ys:
            a=Ys[r]
            assert p==r-a-1 and 3*factors[0]==F(a-3)
            r=factors[0]
            redirects.add(r)
        if cat!='u':
            assert r not in weights
            weights[r]={'x':0,'y':1,'z':2}[cat]
        linked[r].append((cat,p,factors))
    def score(factors):
        return sum(weights.get(a,3) for a in factors if a!=3)
    for cat,p,factors in prs:
        value=score(factors)
        assert value>=dict(x=0,y=1,z=2,u=2,v=2)[cat],(p,cat,factors)
        if cat=='v' and 2==value and all(weights.get(a,3)<=1 for a in factors):
            examples.setdefault('v with XYY',(p,factors))
    for r,edges in linked.items():
        kind=''.join(sorted(c for c,*_ in edges))
        hist[kind]+=1
        assert kind in ('x','y','z','u','uu','uz'),(r,edges)
        points=sum(score(e[-1]) for e in edges)
        if kind=='uz':
            (_,h,U),(_,p,Z)=sorted(edges)
            a,b=Z[0],U[1]
            assert r not in redirects
            assert h+p+1==r and F(p-a)==3*a*b and points>=7,(r,edges)
            assert (p-a)%6==4
            for i,j in ((a,b),(b,a)):
                if weights.get(i,3)<2:
                    assert p-a>3*i and j>p-a
                    assert weights.get(j,3)==3
            examples.setdefault((kind,points),(r,p,h,a,b))
        if kind=='uu':
            (_,p,U),(_,h,V)=sorted(edges)
            a,b=U[1],V[1]
            assert p>r and h>r and p+h+1==3*r
            assert F(p-a)==a*b and points>=8,(r,edges)
            examples.setdefault((kind,points),(r,p,h,a,b))
        if kind=='u':
            assert points>=3
    if show:
        print("Links",dict(sorted(hist.items())),"redirected",len(redirects))
        print("Examples indexed by type and score",examples)

def local(limit):
    types=Counter()
    prs=[]
    for p in primerange(5,limit+1):
        factors=sorted(int(r) for r,h in factorint(F(p)).items() for _ in range(h))
        assert factors.count(3)==int(p%3==1)
        assert all(r==3 or r%3==1 for r in factors)
        k=len(factors)
        cat=('x' if k==1 else ('y' if p%3==1 else 'z') if k==2 else
             ('u' if p%3==1 else 'v') if k==3 else 'w' if p%3==1 else 't')
        types[cat]+=1
        if cat in 'wt':
            continue
        prs.append((cat,p,factors))
    print("Prime sources from 5 through",limit,":",sum(types.values()))
    print("Types",dict(sorted(types.items())))
    verify(prs)
    from random import Random
    rand=Random(114)
    for cutoff in (.1,.25,.5,.6,.8,.9,.97,.99):
        verify([row for row in prs if rand.random()<cutoff],show=False)
    print("Finite tests passed for the full sample and 8 subsets.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please run without -O so assertions remain enabled.")
    identities()
    local(int(argv[1]) if len(argv)>1 else 100000)

def refinement_checks():
    from math import isqrt
    from sympy import isprime
    from fractions import Fraction
    def fifth(p):
        return sum(p**j for j in range(5))
    assert all(isprime(i) for i in [5,7,11,13,19,31,151,331,1063,17351,21787,63601])
    assert F(5)==31 and fifth(31)==5*11*17351 and F(11)==7*19
    assert fifth(19)%151==0 and 151%3==1
    assert F(17351)==13*1063*21787
    assert all(isqrt(r)<5 or F(isqrt(r))!=r for r in (13,1063,21787))
    assert F(31)==3*331 and F(331)%7==0 and fifth(331)%63601==0 and 63601%3==1
    assert Fraction(F(3)*F(5)*F(7),(3*5*7)**2)>2
    assert {i for i in range(60) if i%2==1 and i%3==2 and F(i)%4==1 and i%5 and (3*(F(i)+1))%5 in (1,4)}=={47,59}
    for s in range(4):
        for b in range(4):
            for f in range(4):
                H=29*(2*s+4*b+1+f)-78*(2+s+b)+147
                assert (H-f-2*b)%4==0
    print("Refinement arithmetic passed.")

if __name__=="__main__":
    refinement_checks()
