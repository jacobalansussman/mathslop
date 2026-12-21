"""Exact finite checks of the estimates and an illustrative logarithmic calculation.
No odd perfect number or formal proof is presumed.
"""
from math import comb,log,isqrt,fsum
from random import Random

def check(ok,why):
    if not ok:raise ArithmeticError(why)

def packing():
    # Maximal allowable counts at normalized levels k.
    for r in range(3,12001,2):
        s=1+isqrt(2*r)
        upper=0
        m=1+isqrt(2*r)
        for k in range(2,4+s):
            while comb(m+k,k)>r-1:m-=1
            upper+=m
            if k>s:check(m<=1,'two high sources')
        check(upper**2<=225*r,'level sum')
    print('Packing bound through 11999 checked on all odd inputs.')

def matrix(flows):
    # Balanced nonnegative integer data. Each column has at most one retained entry.
    n=len(flows)
    m=[sum(row) for row in flows]
    check(m==[sum(col) for col in zip(*flows)],'balance')
    picked=[]
    for j in range(n):
        z,i=max((flows[i][j],i) for i in range(n))
        if z>5:picked.append((i,j,z))
    low=sum(m)-sum(b for i,j,b in picked)
    split=sum(b for i,j,b in picked if 4*b<=3*m[i])
    good=[(i,j,b) for i,j,b in picked if 4*b>3*m[i]]
    check(len({i for i,j,b in good})==len(good)==len({j for i,j,b in good}),'matching')
    # For c >= 1, log c <= ceil(log_2 c). Check the weaker exact inequality.
    H=(1+max(m)).bit_length()
    check(split<=5*((low+2)*H+low+2),'loss bound')
    V=[log(1+a) for a in m]
    # This separate floating-point comparison is only a numerical illustration.
    rise=fsum(b*(V[i]-log(1+b)) for i,j,b in picked)
    check(rise<=(low+2)*max(V)+low+1e-6,'illustrative potential inequality')
    return split,low

def examples():
    rng=Random(779)
    peak=0
    for _ in range(3000):
        n=rng.randrange(3,20)
        f=[[0]*n for i in range(n)]
        for _ in range(rng.randrange(1,n*2)):
            cc=rng.sample(range(n),rng.randrange(2,n+1))
            w=2**rng.randrange(0,16)
            for a,b in zip(cc,cc[1:]+cc[:1]):f[a][b]+=w
        s,e=matrix(f)
        peak=max(peak,s/(e+1))
    print('3000 balanced matrices passed. Largest sample split / (low + 1):',round(peak,6))

def binary_tree():
    # Each non-leaf splits the flow evenly between its children, which then
    # merge into the root. This shows how a logarithmic loss can arise.
    for k in range(2,16):
        levels=k
        low=8*(2**k-1)
        split=8*k*2**k
        check(split>k*low and split<=(k+1)*low,'binary tree')
    print('Abstract binary-tree illustration passed. No number-theoretic realization assumed.')
if __name__=='__main__':
    packing()
    examples()
    binary_tree()

def integer_cut():
    from math import gcd,prod
    from itertools import combinations, product
    total=0
    for h in range(1,6):
        for ps in combinations([3,5,7,11,13,17,19,23],h):
            for aa in product([1,2,4,6],repeat=h):
                xs=[p**(a+1) for p,a in zip(ps,aa)]
                X=prod(xs)
                Z=prod(x-1 for x in xs)
                # Clip each internal incoming valuation to the amount available.
                # Clipping is unnecessary on a subset of an odd perfect number.
                U=prod(p**a for p,a in zip(ps,aa))
                V=prod((x-1)//(p-1) for p,x in zip(ps,xs))
                Y=gcd(U,V)
                check(X>Z and (X-Z)%Y==0 and X-Z>=Y,'integer gap')
                check(X-Z<=sum(X//x for x in xs),'product inequality')
                check(min(p**a for p,a in zip(ps,aa))*Y<=h*X,'cut bound')
                total+=1
    print(total,'exact integer cut examples, including clipped internal valuations.')
if __name__=='__main__':integer_cut()
