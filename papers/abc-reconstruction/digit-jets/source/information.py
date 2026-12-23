"""Independent checks of filtered ranks, global index, and tensor cuts.
Python 3.10+, no dependencies. Run with assertions enabled.
"""
from math import comb, prod, factorial
from itertools import product
from collections import Counter
from fractions import Fraction
import json


def profile(p, ds):
    assert ds[0]==0 and list(ds)==sorted(ds)
    return [p**(i+d) for i,d in enumerate(ds)]


def w(a,p,ds):
    val=0
    for m in profile(p,ds):
        val+=a%p*m
        a//=p
    assert not a
    return val


def teich_digits(x,p,n):
    out=[]
    for i in range(n):
        a=x%p
        out.append(a)
        x=(x-pow(a,p**n,p**n))//p
    return out


def check_flag(p,ds):
    # The coordinate monomial indexed by a has finite-difference degree a.
    # Triangularity in the binomial basis proves equality for every cut.
    n=len(ds)
    D=p**n
    table=[teich_digits(x,p,n) for x in range(D)]
    assert len(set(map(tuple,table)))==D
    prev=-1
    for a in range(D):
        current=w(a,p,ds)
        assert current>prev
        prev=current
        digs=[a//p**i%p for i in range(n)]
        f=[prod(x**b for x,b in zip(t,digs))%p for t in table]
        for _ in range(a):
            f=[(y-x)%p for x,y in zip(f,f[1:]+f[:1])]
        assert set(f)=={prod(factorial(b) for b in digs)%p}
    return dict(p=p,offsets=ds,functions=D,top=prev)


def crt_index():
    # First offset at the second digit, at 2 and 3.
    D=5
    ps={2:[0,1,1],3:[0,1]}
    h={p:sum(w(a,p,d)<=D for a in range(D+1)) for p,d in ps.items()}
    factors=[prod(p for p in ps if a>=h[p]) for a in range(D+1)]
    M=prod(ps)
    # Test membership by evaluating a function on 0,...,D and differencing
    # above the permitted degree. This also handles reductions of constants.
    ok=0
    basis=[[comb(x,a) for a in range(D+1)] for x in range(D+1)]
    for coeff in product(range(M),repeat=D+1):
        vals=[sum(c*v for c,v in zip(coeff,row)) for row in basis]
        accepted=True
        for p in ps:
            f=vals
            for j in range(h[p]):
                f=[b-a for a,b in zip(f,f[1:])]
            if any(z%p for z in f):
                accepted=False
                break
        assert accepted==all(c%a==0 for c,a in zip(coeff,factors))
        ok+=accepted
    assert ok*prod(factors)==M**(D+1)
    return dict(degree=D,ranks=h,diagonal=factors,index=prod(factors),
                tuples=M**(D+1),accepted=ok)


def tensor(p,ds,m):
    # Independent copies. Count how often both the penultimate and the
    # final power of the tensor filtration are below their own means.
    W=profile(p,ds)
    pm=Counter({0:1})
    for _ in range(m):
        pm=Counter({k:sum(pm[k-j] for j in range(p)) for k in range((p-1)*m+1)})
    H=(p-1)*m
    share=0
    for v in product(range(H+1),repeat=len(ds)):
        if all(sum(a*(2*b-H) for a,b in zip(W[:i],v[:i]))<=0
               for i in (len(ds)-1,len(ds))):
            share+=prod(pm[x] for x in v)
    return dict(p=p,offsets=ds,copies=m,
                rho_squared=str(Fraction(sum(t*t for t in W[:-1]),sum(t*t for t in W))),
                joint_rank_numerator=share,dimension=p**(m*len(ds)))


def global_example():
    # Costs in bits for one offset at 2, starting in position j (counting from zero).
    # Compute ranks by binary search, without using the asymptotic formula.
    out=[]
    for j in (1,5,12):
        for a in (4,8,12,16,32):
            D=2**a-1
            ds=[int(k>=j) for k in range(a)]
            lo,hi=0,D+1
            while lo+1<hi:
                mid=(lo+hi)//2
                if w(mid,2,ds)<=D:lo=mid
                else:hi=mid
            h=lo+1
            assert h==(D+1 if a<=j else 2**(a-1))
            out.append(dict(j=j,degree=D,bits_per_rank=str(Fraction(D+1-h,D+1))))
    return out


if __name__=="__main__":
    cases=[(p,[0]+list(ds)) for p,n in [(2,5),(3,3),(5,2)]
           for ds in product(range(3),repeat=n-1) if sorted(ds)==list(ds)]
    print(json.dumps(dict(flags=[check_flag(*c) for c in cases],global_index=crt_index(),
            cost=global_example(),tensor=[tensor(2,[0,d],m) for d in (0,1) for m in (1,9,51,201)]),indent=2))
