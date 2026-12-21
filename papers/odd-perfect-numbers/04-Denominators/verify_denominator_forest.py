"""Research. Exact enumeration over reduced abundancy denominators.
Python 3.10+ with sympy for finding factors. Factor certificates are checked
using integer arithmetic. Default run X=10**36, C=10**16. See companion note.
"""
from functools import lru_cache
from math import gcd, prod, isqrt
from time import monotonic
import argparse
from sympy import factorint

def check(ok):
    if not ok:
        raise ArithmeticError("verification failure")

def iroot(n,beta):
    a, b = 0, 1 << ((n.bit_length()+beta-1)//beta)
    while b-a > 1:
        m=(a+b)//2
        if m**beta <= n:
            a=m
        else:
            b=m
    check(a**beta<=n<(a+1)**beta)
    return a

@lru_cache(None)
def prime_certificate(p):
    # Lucas criterion with possibly different witnesses for each q | p-1.
    if p < 10_000:
        check(p>=2 and all(p%i for i in range(2,isqrt(p)+1)))
        return True
    for q in certified(p-1):
        for a in range(2,p):
            check(pow(a,p-1,p)==1)
            if gcd(pow(a,(p-1)//q,p)-1,p)==1:
                break
        else:
            raise ArithmeticError("no witness")
    return True

@lru_cache(None)
def certified(z):
    fs={int(p):int(a) for p,a in factorint(z).items()}
    check(z>=1 and all(2<=p<=z and a>0 for p,a in fs.items()))
    check(prod(p**a for p,a in fs.items())==z)
    check(all(prime_certificate(p) for p in fs))
    return fs

def denominators(y,beta):
    # Sieve by the radical. All entries are odd, represented at index D//2.
    limit=iroot(y//3,beta)
    r=[1]*((limit+1)//2)
    for p in range(3,limit+1,2):
        if r[p//2]==1:
            for j in range(p//2,len(r),p):
                r[j]*=p
    for D in range(3,limit+1,2):
        if r[D//2]*D**beta<=y:
            d=certified(D)
            check(prod(d)==r[D//2])
            yield D,d

def enumerate_hits(X,C_num,C_den=1, *, beta=3, reduced=True, trace=False):
    # Test C_den*n > C_num*rad(n)*D**beta, all integers.
    Y=(C_den*X-1)//C_num
    maxcap=isqrt(2*iroot(Y//3,beta)*X)
    hits=set()
    nodes=adds=starts=termchecks=0
    start=monotonic()
    @lru_cache(None)
    def components(p,seed):
        opts=[]
        a,w=1,p
        while w<=maxcap:
            if a%2==0 or (a%4==p%4==1 and not (reduced and seed and a==1)):
                opts.append((a,w,(p*w-1)//(p-1)))
            a,w=a+1,w*p
        return opts

    def visit(n,s,R,t,A,B):
        # n = all selected full components, s=sigma(n), R=rad(n).
        # t records the signed prime exponents of D*s/n.
        # A is the support of n. B contains 2 and the other excluded primes.
        nonlocal nodes,adds,termchecks
        nodes+=1
        h=1
        required=optional=0
        min_extra=min_rad=1
        for p,v in t.items():
            if v<=0:
                continue
            if p in A or p in B:
                h*=p**v
            elif p in d:
                required=max(required,p)
                min_extra*=p**max(v,2 if reduced else 1)
                min_rad*=p
            else:
                optional=max(optional,p)
        if h>=2*D or gcd(h,D)>1 or n*min_extra>X or R*min_rad>Rmax:
            return
        # Test the option of stopping BEFORE pruning strict extensions.
        if not required and C_den*n>C_num*R*D**beta:
            termchecks+=1
            if n//gcd(s,n)==D:
                hits.add(n)
                if trace:
                    print("hit",n,D,R,flush=True)
        if not (required or optional):
            return
        if (D*s//(n*h)+1)*h>=2*D:
            return
        p=required or optional
        if not required and h*p**t[p]<2*D:
            visit(n,s,R,t,A,B|{p})
        if R*p>Rmax:
            return
        for a,w,f in components(p,p in d):
            N=n*w
            if w>cap or N>X:
                break
            if (a%2 and s%2==0) or (p in d and a<t[p]) or s*f>=2*N:
                continue
            if t[p]>a and h*p**(t[p]-a)>=2*D:
                continue
            # f divides U*(m/w), and m/w=n*(m/N).
            if N*(f//gcd(f,n))>=2*D*X:
                continue
            T=t.copy()
            T[p]-=a
            for q,e in certified(f).items():
                T[q]=T.get(q,0)+e
            adds+=1
            visit(N,s*f,R*p,T,A|{p},B)
    for D,d in denominators(Y,beta):
        starts+=1
        cap=isqrt(2*D*X)
        Rmax=Y//D**beta
        visit(1,1,1,d,set(),{2})
        if trace and starts%5000==0:
            print('progress',D,starts,nodes,round(monotonic()-start,1),flush=True)
    print('X',X,'C',C_num,C_den,'beta',beta,'reduced',reduced,'denominators',starts,
          'states',nodes,'includes',adds,'terminal_tests',termchecks,
          'hits',len(hits),flush=True)
    return hits

def small_check():
    beta=3
    # Independent all-odd divisor sieve for BOTH the original and reduced domains.
    X=500_000
    sigma=[0]*(X+1)
    radical=[1]*(X+1)
    for d in range(1,X+1,2):
        prime=d>1 and sigma[d]==1
        for m in range(d,X+1,2*d):
            sigma[m]+=d
            if prime:
                radical[m]*=d
    for reduced in (False,True):
        expected=set()
        for m in range(3,X+1,2):
            if sigma[m]%4==0 or sigma[m]>=2*m:
                continue
            D=m//gcd(m,sigma[m])
            if 100_000*m<=radical[m]*D**beta:
                continue
            if reduced and any(m%(p*p) for p in certified(D)):
                continue
            expected.add(m)
        found=enumerate_hits(X,1,100_000,reduced=reduced)
        check(found==expected and len(found)>0)
    print("Independent positive-control comparisons passed.")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--power",type=int,default=36)
    parser.add_argument("--quintic",action="store_true",help="Test exponent 5 with constant 10**22")
    parser.add_argument("--only-small",action="store_true")
    parser.add_argument("--full",action="store_true",help="Also allow q || m with q | D")
    args=parser.parse_args()
    small_check()
    if not args.only_small:
        check(args.power>=(22 if args.quintic else 16))
        results=enumerate_hits(10**args.power,10**(22 if args.quintic else 16),
                               beta=5 if args.quintic else 3,reduced=not args.full,trace=True)
        print('certified factorizations',certified.cache_info().currsize,
              'certified primes',prime_certificate.cache_info().currsize)
        check(not results)
