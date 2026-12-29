"""Exhaust fixed exponents in two ways, without specifying any candidate primes."""
from incidence import diagrams, solve
from math import prod, isqrt


def cut_solve(a, c, M, mode):
    """Small cases only. Use suffix bounds, trial division and direct row checks."""
    k=len(a)
    odd=mode in ('restricted','odd-perfect')
    exact=mode in ('perfect','odd-perfect')
    target=prod(t+1 for t in a)
    if exact and (prod(c)!=2 or tuple(map(sum,zip(*M)))!=tuple(a)):
        return []
    if not exact and (target%prod(c) or (odd and target%4!=2)):
        return []

    def visit(x):
        i=len(x)
        if i==k:
            for h in range(k):
                if (x[h]**(a[h]+1)-1)//(x[h]-1)!=c[h]*prod(p**v for p,v in zip(x,M[h])):
                    return
                if not exact and any(c[h]%p==0 and sum(row[j] for row in M[:h+1])!=a[j]
                                     for j,p in enumerate(x)):
                    return
            yield x
            return
        Q=prod(c[i:])*prod(p**sum(row[j] for row in M[i:]) for j,p in enumerate(x))
        if Q<=1:
            return
        s=sum(a[j]-sum(row[j] for row in M[i:]) for j in range(i,k))
        gap=Q-1 if s==0 else (2 if odd and Q%2 else 1)
        lo=x[-1]+1 if x else (3 if odd else 2)
        hi=((k-i)*Q-1)//gap
        # A singleton has Q = 1+p+...+p^a, strictly increasing in p.
        if i==k-1:
            while lo<hi:
                mid=(lo+hi)//2
                if (mid**(a[i]+1)-1)//(mid-1)<Q:
                    lo=mid+1
                else:
                    hi=mid
        for p in range(lo,hi+1):
            if p**s>=Q:
                break
            if all(p%d for d in range(2,isqrt(p)+1)):
                yield from visit(x+(p,))
    return list(visit(()))


if __name__=='__main__':
    cases=[('perfect',(2,1),2,[28]),('harmonic',(2,1),54,[28]),
           ('harmonic',(2,1,1),2160,[140]),('restricted',(1,2,2),1080,[]),
           ('restricted',(2,1,2),1080,[]),('restricted',(2,2,1),1080,[])]
    for mode,a,expected_count,expected in cases:
        count=0
        found=[]
        for c,M in diagrams(a,mode):
            count+=1
            points=solve(a,c,M,mode=mode)
            if sorted(points)!=cut_solve(a,c,M,mode):
                raise ArithmeticError((mode,a,c,M))
            for point in points:
                found.append(prod(x**b for x,b in zip(point,a)))
        if count!=expected_count or sorted(found)!=expected:
            raise ArithmeticError((mode,a,count,found))
        print(mode,a,'charts',count,'integers',sorted(found),'cut check passed',flush=True)
