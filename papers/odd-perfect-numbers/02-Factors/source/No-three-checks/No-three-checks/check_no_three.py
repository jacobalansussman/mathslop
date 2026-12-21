"""Verify the finite proof in Odd-perfect-without-three.pdf, using only Python 3.
The large-sieve estimate and the factor-count identities are mathematical inputs.
No full factorization of a divisor sum is needed.
"""
import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from pathlib import Path

def require(ok, why):
    if not ok: raise ArithmeticError(why)

def sigma(p,a):
    return sum(p**i for i in range(a+1))

def load():
    global parts
    data=json.loads(Path(__file__).with_name('no_three_data.json').read_text())
    prime={2}
    for p in sorted(map(int,data['order'])):
        a,fs=data['order'][str(p)]
        require(p>2 and all(int(r) in prime and e>=1 for r,e in fs.items()),'prime dependencies')
        require(prod(int(r)**e for r,e in fs.items())==p-1,'order factorization')
        require(pow(a,p-1,p)==1 and all(pow(a,(p-1)//int(r),p)!=1 for r in fs),'order')
        prime.add(p)
    parts={}
    for key,fs in data['parts'].items():
        p,a=map(int,key.split(','))
        d={int(r):v for r,v in fs.items()}
        require(all(r in prime and r>2 and v>0 for r,v in d.items()),'factor primality')
        require(sigma(p,a)%prod(r**v for r,v in d.items())==0,'divisor list')
        parts[key]=d
    print('Verified',len(prime)-1,'order certificates and',len(parts),'partial divisor lists.')

def partial(p,a):
    return parts.get(f'{p},{a}',{})

def primes(left,right):
    return [n for n in range(left,right) if n>=2 and all(n%d for d in range(2,isqrt(n)+1))]

def conflict(initial,forbidden,limits):
    nsix,other,budget=limits
    def visit(forced,assigned,extra):
        # forced gives lower bounds on the exponents. Its keys, even with bound zero,
        # are known to divide N in this branch. extra is the subset from nonsquares.
        if forbidden.intersection(forced):return True
        if any(v>assigned.get(p,10) for p,v in forced.items()):return True
        used=sum(8*a+6 for p,a in assigned.items() if p%3==2 and a>=4)
        used+=6*sum(v for p,v in extra.items() if p%3==1)
        if used>budget:return True
        rem=[p for p in forced if p not in assigned]
        if not rem or len(assigned)>70:return False  # no exclusion inferred
        def options(p):
            z=[2,4]
            if p%12==1 and 1 not in assigned.values():z.append(1)
            if list(assigned.values()).count(6)<nsix:z.append(6)
            if other and other not in assigned.values():z.append(other)
            return [a for a in z if a>=forced[p] and not(p%3==1 and a%3==2)
                    and (p%3!=2 or a<4 or used+8*a+6<=budget)]
        p=min(rem,key=lambda p:(len(options(p)),p.bit_length()))
        for a in options(p):
            ff=forced.copy()
            ee=extra.copy()
            for r,v in partial(p,a).items():
                ff[r]=ff.get(r,0)+v
                if a!=2:ee[r]=ee.get(r,0)+v
            nxt=assigned.copy()
            nxt[p]=a
            if not visit(ff,nxt,ee):return False
        return True
    return visit(dict.fromkeys(initial,0),{},{})

def upper(limits,with5):
    base=[5] if with5 else []
    bad=set() if with5 else {5}
    pool=primes(5,701)
    for _ in range(3):
        for p in pool:
            if conflict([p]+base,bad,limits):bad.add(p)
        pool=[p for p in pool if p not in bad]
    edges={(p,q) for p,q in combinations(pool,2) if conflict([p,q]+base,bad,limits)}
    @lru_cache(None)
    def best(ps):
        if not ps:return Q(0)
        p=ps[0]
        return max(best(ps[1:]),Q(1,p-1)+best(tuple(q for q in ps[1:] if (p,q) not in edges)))
    cost=best(tuple(pool))
    # For 5 the logarithmic bound log(5/4) <= 1/4 - 1/40 is used.
    if with5:
        if 5 not in pool:return Q(0),len(pool),len(edges)
        cost-=Q(1,40)
    return cost,len(pool),len(edges)

def run():
    # A common upper bound for the weighted X targets. The infinite tail starts
    # after 20000 and is bounded by the integral of x^(-2).
    def prime(n):return all(n%d for d in range(2,isqrt(n)+1))
    xi=sum(Q(1,max(701,sigma(i,2))) for i in primes(5,20001) if prime(sigma(i,2)))+Q(1,20000)
    print('X weight <',up(xi))
    require(xi<Q('0.0044'),'X weight')
    pp=primes(701,4000)
    require(len(pp)>=166,'high list length')
    for limits in [(0,0,166),(1,0,124),(2,0,82),(3,0,40),(0,8,82),(0,10,40)]:
        h,d,k=limits
        exc=2*h+max(0,d-4)
        z=sum(Q(1,p) for p in pp[:k])
        for with5 in [False,True]:
            small,n,e=upper(limits,with5)
            total=small+Q('0.101')+Q('0.133')+z+7*xi+Q(2*exc+1,701)+Q(1,700)
            print('six,other,budget',limits,'5 present',with5,'pool',n,'edges',e,
                  'small <=',up(small),'other <=',up(z),'total <=',up(total),flush=True)
            require(total<Q("0.693"),"combined log upper bound")

def up(x):
    n=(x.numerator*10**9+x.denominator-1)//x.denominator
    return '%d.%09d'%divmod(n,10**9)
if __name__=='__main__':
    load()
    run()
