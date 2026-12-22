"""Regenerate results.json with Python 3.10+. All checks use the standard library."""
from itertools import combinations, product
from collections import Counter
from random import Random
from fractions import Fraction as F
from math import prod
import json
from finite import require, solve, valid, canonical, refine, degree
from designs import Field, min_pair_block, min_triple_block, pentagon_encode, pentagon_decode


def partitions():
    total=0
    for n in range(1,6):
        allrows=set(map(canonical,product(range(n),repeat=n)))
        for a in allrows:
            expected={b for b in allrows if degree(b,a)==1}
            got=list(refine(a))
            require(len(got)==len(expected) and set(got)==expected)
            total+=1
    return total


def random_networks():
    rng=Random(23019)
    trials=feasible=compared=0
    for n,m,count in ((3,4,450),(4,3,150),(4,4,75)):
        def col():
            b=rng.choice((1,1,2,2,3))
            return canonical(rng.randrange(b) for _ in range(n))
        def scope():
            return tuple(sorted(rng.sample(range(m),rng.randint(1,min(2,m)))))
        for _ in range(count):
            a=[col() for i in range(m)]
            y=[col() for i in range(m)]
            caps=[rng.choice((1,2,2,3,4)) for i in range(m)]
            edges=[(scope(),scope(),rng.choice((1,1,2,3))) for _ in range(rng.randint(1,5))]
            expect=solve(a,y,caps,edges,brute=True)
            feasible+=int(expect is not None)
            for order in (tuple(range(m)),tuple(reversed(range(m))),tuple(rng.sample(range(m),m))):
                result=solve(a,y,caps,edges,order)
                require((result is None)==(expect is None))
                if result is not None:
                    require(valid(a,y,caps,edges,result))
                compared+=1
            trials+=1
    return dict(instances=trials,feasible=feasible,order_tests=compared)


def threshold():
    exhaustive=extra=0
    for b in (1,2,3):
        f=Field(b)
        for t in ((2,3,4) if b==2 else (2,3) if b==1 else (2,)):
            rows=f.rows(f.q+1,t)
            for data in product(range(f.q),repeat=t):
                y=[f.dot(u,data) for u in rows]
                for J in combinations(range(len(rows)),t):
                    require(f.decode([rows[i] for i in J],[y[i] for i in J])==data)
                    exhaustive+=1
    rng=Random(81720)
    for b in range(3,9):
        f=Field(b)
        for _ in range(200):
            t=rng.randint(2,min(6,f.q))
            rows=rng.sample(f.rows(f.q+1,t),t)
            data=tuple(rng.randrange(f.q) for i in range(t))
            require(f.decode(rows,[f.dot(r,data) for r in rows])==data)
            extra+=1
    for m in range(3,258):
        k=min_pair_block(m)
        require(k%2==0 and 2**(k//2-1)<m-1<=2**(k//2))
    return dict(exhaustive_decodes=exhaustive,seeded_decodes=extra,
                min_blocks={m:min_pair_block(m) for m in (3,4,5,6,9,10,17,257)})


def triples():
    decoded=classes=0
    for b in (1,2,3):
        f=Field(b)
        rows=f.hyperoval(f.q+2)
        for J in combinations(rows,3):
            counts=[Counter() for _ in range(3)]
            for data in product(range(f.q),repeat=3):
                y=tuple(f.dot(r,data) for r in J)
                require(f.decode(J,y)==data)
                decoded+=1
                for i in range(3):
                    counts[i][y[:i+1]]+=1
            for i,hist in enumerate(counts):
                require(len(hist)==f.q**(i+1) and set(hist.values())=={f.q**(2-i)})
                classes+=len(hist)
    for m in range(4,259):
        k=min_triple_block(m)
        require(k%3==0 and 2**(k//3-1)<m-2<=2**(k//3))
    return dict(exhaustive_decodes=decoded,posterior_cells=classes,
                min_blocks={m:min_triple_block(m) for m in (4,5,6,7,10,11,18,258)})


def support():
    # A random shared root. Each vertex sees it along with its private child.
    # Check equality of support intersection and joint support exactly.
    rng=Random(23319)
    count=0
    for _ in range(250):
        # Each row gives a probability of 1 in halves.
        root=[rng.randrange(3) for _ in range(2)]
        kids=[[[rng.randrange(3) for w in range(2)] for x in range(2)] for _ in range(3)]
        def toss(s,v): return s if v else 2-s
        weights={}
        for x,w,a,b,c in product(range(2),repeat=5):
            local=(a,b,c)
            num=toss(root[x],w)*prod(toss(k[x][w],z) for k,z in zip(kids,local))
            if num:
                weights[x,tuple((w,z) for z in local)]=num
        require(sum(weights.values())==32)
        for x,state in weights:
            for J in ((0,1),(0,2),(1,2),(0,1,2)):
                sets=[{xx for xx,ss in weights if ss[i]==state[i]} for i in J]
                truth={xx for xx,ss in weights if all(ss[i]==state[i] for i in J)}
                require(set.intersection(*sets)==truth)
                count+=1
    # The unconstrained one-copy example has independent singleton observations.
    xs=[(x,tuple((r+i*x)%3 for i in range(3))) for x,r in product(range(2),range(3))]
    for i in range(3):
        for x in (0,1):
            require(sorted(s[i] for xx,s in xs if xx==x)==[0,1,2])
    for i,j in combinations(range(3),2):
        require(len({(s[i],s[j]) for x,s in xs})==6)
    return dict(intersection_checks=count,unrestricted_pairs=3)


def hypergraphs():
    # Uniform mixture over all permutations of the minimal hitting sets.
    cases=0
    for m in range(3,10):
        for t in range(2,m+1):
            teams=tuple(map(set,combinations(range(m),t)))
            covers=[c for j in range(m+1) for c in combinations(range(m),j)
                    if all(f.intersection(c) for f in teams)]
            h=min(map(len,covers))
            require(h==m-t+1)
            sizes=[c for c in covers if len(c)==h]
            loads=[F(sum(v in c for c in sizes),len(sizes)) for v in range(m)]
            require(set(loads)=={F(m-t+1,m)})
            cases+=1
    return cases


def pentagon():
    count=0
    for v in range(1<<10):
        x=tuple(((v>>(2*i))&3) | (((7*i+v)%32)<<2) for i in range(5))
        b,a=pentagon_encode(x)
        for i in range(5):
            require(pentagon_decode(i,b,a[i],x[i-1],x[(i+1)%5])==x[i])
            count+=1
    # Separately check all vectors in a basis of the linear transformation.
    for j in range(35):
        x=tuple((1<<j)>>(7*i)&127 for i in range(5))
        b,a=pentagon_encode(x)
        require(tuple(pentagon_decode(i,b,a[i],x[i-1],x[(i+1)%5]) for i in range(5))==x)
    return dict(recoveries=count,basis_vectors=35)


def thin():
    # Small exact test of the subalphabet selection lemma. Symbols from [8].
    # Two receivers know each other's symbols. Their shared message is the
    # difference of high parts; one private bit disambiguates each low part.
    data=list(product(range(8),repeat=2))
    def msg(x): return (x[0]//2-x[1]//2)%4
    lists=[{(msg(x),x[1-i]):{u[i] for u in data if msg(u)==msg(x) and u[1-i]==x[1-i]}
            for x in data} for i in range(2)]
    counts=Counter()
    for A,B in product(combinations(range(8),2),repeat=2):
        good=[x for x in product(A,B)
              if all(len(lists[i][msg(x),x[1-i]].intersection(S))==1 for i,S in enumerate((A,B)))]
        counts[len(good)]+=1
    expected=F(sum(k*v for k,v in counts.items()),sum(counts.values()))
    require(expected>=4*(1-2*F(1,7)))
    return dict(subgrids=sum(counts.values()),average_good_fraction=str(expected/4))


if __name__=='__main__':
    print(json.dumps(dict(partition_domains=partitions(),networks=random_networks(),threshold=threshold(),triples=triples(),support=support(),
                          coalitions=hypergraphs(),pentagon=pentagon(),restriction=thin()),indent=2))
