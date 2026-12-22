"""Rebuild results.json. No optimization packages or numerical tolerances."""
from collections import Counter
from itertools import product,combinations
from random import Random
import json
from strategies import Graph,require,prices
from cuts import Chain,ordered,join
from certify import CASES,certify


def compare(chain,weights,graph=None):
    fifo=ordered(chain.m,weights)
    s=chain.construct(weights)
    base=chain.baseline(fifo)
    paid=chain.cost(weights,s)
    require(chain.baseline(weights)<=base<=paid<=base*chain.defect_bound(weights))
    if graph:
        optimum,_=graph.solve(weights,reduced=False)
        require(base<=optimum<=paid)
    if chain.clean():
        require(base==paid)
        for i in range(chain.m):
            require(join(s[i],chain.a[i+1])==join(chain.a[i],s[i+1]))
        for u,v in fifo:
            require(chain.cost({(u,v):1},s)==chain.baseline({(u,v):1}))
    return base,paid


def trial(m,rng):
    return Counter(tuple(sorted((rng.randrange(m+1),rng.randrange(m+1))))
                   for _ in range(10))


def small():
    rng=Random(89371)
    counts=Counter()
    words=list(product(range(2),repeat=4))
    for n in range(1,5):
        for rows in combinations(words,n):
            ch=Chain(rows)
            gr=Graph(rows)
            counts['supports']+=1
            counts['resolved']+=int(ch.clean())
            counts['stars']+=int(ch.star)
            if ch.star:
                require(ch.clean())
            for w in (trial(3,rng),Counter({(0,3):3,(1,1):1,(2,2):1})):
                compare(ch,w,gr)
                counts['cost_checks']+=1
                g=ch.peelable()
                if g is not None:
                    alpha,beta=prices(3,w)
                    preferred=g if beta[1]>alpha[1] else ch.a[1]
                    brute=min(ch.cost(w,[ch.a[0],preferred,v,ch.a[3]]) for v in gr.rows[2])
                    require(brute==gr.solve(w,reduced=False)[0])
                    counts['peel_tests']+=1
            for u,i,v in ch.delta:
                if ch.delta[u,i,v]>1:
                    w=Counter({(u,i):1,(i,v):1,(u,v):1})
                    require(gr.solve(w,reduced=False)[0]>ch.baseline(w))
                    counts['strict_witnesses']+=1
    return dict(counts)


def longer():
    rng=Random(7801)
    counts=Counter()
    for m in range(3,10):
        for _ in range(30):
            n=rng.randint(3,9)
            rows=sorted(rng.sample(list(product(range(2),repeat=m+1)),n))
            wt=[rng.randrange(1,5) for _ in rows]
            ch=Chain(rows,wt)
            for j in range(4):
                compare(ch,trial(m,rng))
                counts['weighted']+=1
            # Independent visible subsets of underlying bits.
            bits=rng.randint(2,4)
            at=[rng.randrange(2**bits) for i in range(m+1)]
            for k in range(bits):
                at[rng.randrange(m+1)]|=1<<k
            rows=[tuple(z&mask for mask in at) for z in range(2**bits)]
            ch=Chain(rows)
            require(ch.clean())
            for j in range(4):
                compare(ch,trial(m,rng))
                counts['resolved_coordinate']+=1
    return dict(counts)


def delayed():
    ch=Chain([(0,0,0,0),(0,0,0,1),(1,0,0,0)])
    only=[k for k,v in ch.delta.items() if v>1]
    require(only==[(0,1,3),(0,2,3)])
    return only


if __name__=='__main__':
    print(json.dumps(dict(small=small(),long=longer(),delayed=delayed(),
                          certificates=[certify(c) for c in CASES]),indent=2))
