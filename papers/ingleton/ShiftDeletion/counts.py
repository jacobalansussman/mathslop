"""Finite checks of the deletion criterion. Python 3.10+, standard library.
Exact upper rounding at s=1/6, gamma=2/3. No search over real weights."""
from itertools import permutations
from math import factorial, comb, isqrt
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def mul(x,y):
    return tuple(x[i] for i in y)

def inv(x):
    return tuple(x.index(i) for i in range(len(x)))

def permutation_group(n):
    group=list(permutations(range(n)))
    index={g:i for i,g in enumerate(group)}
    return [[index[mul(x,y)] for y in group] for x in group]

def cyclic(n):
    return [[(i+j)%n for j in range(n)] for i in range(n)]

K=10**12
@lru_cache(None)
def cbrt_up(n):
    lo,hi=0,(n+1)*K
    target=n*K**3
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3>=target:
            hi=mid
        else:
            lo=mid
    return hi if n else 0

def profile_test(group):
    n=len(group)
    allmask=(1<<n)-1
    members=[[x for x in range(n) if a>>x&1] for a in range(allmask+1)]
    shift=[[1<<group[x].index(y) for y in range(n)] for x in range(n)]
    def left(w,mask):
        return sum(1<<group[w][x] for x in members[mask])
    def edge_count(B,mask):
        return sum(not (shift[x][y]&B) for x in members[mask] for y in members[mask])
    # For each deletion of shifts and each possible intersection, minimize
    # the edge count at each retained size. Deleting exactly b-1 is enough.
    @lru_cache(None)
    def cost(B,T):
        if not T:
            return 0
        smallest={}
        r=T
        while r:
            k=r.bit_count()
            smallest[k]=min(smallest.get(k,n*n+1),edge_count(B,r))
            r=(r-1)&T
        return cbrt_up(max((T.bit_count()-k+1)**5*e for k,e in smallest.items()))
    strict=0
    for S in range(1,allmask+1):
        t=S.bit_count()
        slices=[S & left(w,S) for w in range(n)]
        values=[]
        for B in range(allmask+1):
            # At s=1/6 the desired normalized power is
            # (sum_w max_b (b^5 E_w)^(1/3))^(3/2) / t^6.
            u=sum(cost(B,T) for T in slices)
            values.append(1+isqrt(u**3*K-1) if u else 0)
        best=[0]*(allmask+1)
        for B in reversed(range(allmask)):
            best[B]=values[B]+min(best[B|1<<z] for z in members[B^allmask])
        cap=t**6*K**2
        assert best[0]<=cap,(n,S,best[0],cap)
        if t==1:
            assert best[0]==cap
        strict+=best[0]<cap
    return allmask,strict

def intersection(a):
    G=list(permutations(range(a)))
    N=factorial(a)
    D={0,1}
    S={x for x in G if len(set(x[:2])&D)==1}
    ext=[z for z in G if set(z[:2]).isdisjoint(D)]
    q,q0=comb(a,2),comb(a-2,2)
    assert len(S)*q==2*N*(a-2) and len(ext)*q==N*q0
    for w in S:
        T=S&{mul(w,x) for x in S}
        both=D&set(w[:2])
        rare={x for x in T if set(x[:2]).isdisjoint(both)}
        assert 2*len(T)==len(S) and (a-2)*len(rare)==len(T)
        for z in ext:
            pairs=[(x,mul(x,z)) for x in T if mul(x,z) in T]
            assert len(pairs)*q*q0==2*N*(a-3)
            assert all((x in rare)!=(y in rare) for x,y in pairs)
    print('PASS permutation counts for S%d, %d intersection/shift pairs'%(a,len(S)*len(ext)))

def traces():
    G=list(permutations(range(3)))
    # Unnormalized integer weights. The first calculation sums in w
    # and the second traces the products of the endpoint Gram matrix
    # with each translation, then compares their doubled contractions.
    S=set(G[:4])
    u={(w,x): ((3*i+7*j)%11+1) if x in S and mul(inv(w),x) in S else 0
       for i,w in enumerate(G) for j,x in enumerate(G)}
    F={z:sum(u[w,x]*u[w,mul(x,z)] for w in G for x in G) for z in G}
    Kxy={(x,y):sum(u[w,x]*u[w,y] for w in G) for x in G for y in G}
    for z in G:
        assert F[z]==F[inv(z)]==sum(Kxy[mul(x,z),x] for x in G)
        for h in G:
            assert F[mul(inv(z),h)]==sum(Kxy[mul(x,z),mul(x,h)] for x in G)
    assert len(set(F.values()))>1
    print('PASS noncommutative shift traces and their Gram products')

if __name__=='__main__':
    tot=strict=0
    for g in [cyclic(i) for i in range(1,8)]+[permutation_group(3)]:
        a,b=profile_test(g)
        tot+=a
        strict+=b
    print('PASS common order at s=1/6 for %d nonempty sets, %d strict checks'%(tot,strict))
    for i in (5,6):
        intersection(i)
    traces()
