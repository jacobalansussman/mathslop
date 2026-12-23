"""Test machines, including Note 2 and an extra coordinate for one word."""
from itertools import product
from random import Random
from structure import check,Program,blocks,rank

MASKS=((7665,27904,65043),(4320,63496,11873))


def base_rule(b,x,y):
    xy=sum(y<<(4*i) for i in range(4) if x>>i&1)
    return (x&y&8)|sum(((xy&m).bit_count()&1)<<k for k,m in enumerate(MASKS[int(b)]))


def reference(H):
    def step(h,b,x,y):
        return base_rule(b,x,y)&(3 if h==H else 15)
    return Program(1,{b:base_rule(b,8,8) for b in '01'},(4,)*(H-1),
        {h:{(b,i,j):step(h,b,1<<i,1<<j) for b,i,j in product('01',range(4),range(4))}
         for h in range(2,H+1)})


def plus_point(P,word):
    """Direct sum with the point indicator. This need not be minimal."""
    sets=[sorted(S) for S in blocks(word)]
    H=len(sets)
    check(H==len(P.widths)+1)
    inputs=P.inputs.copy()
    for i,w in enumerate(sets[0]):
        inputs[w]^=1<<(P.widths[0]+i)
    layers={h:d.copy() for h,d in P.layers.items()}
    for h in range(2,H+1):
        offset=P.widths[h-2]
        child=sets[h-2]
        for i,u in enumerate(sets[h-1]):
            mid=len(u)//2+1
            a=offset+child.index(u[1:mid])
            b=offset+child.index(u[mid:])
            layers[h][u[0],a,b]=1 if h==H else 1<<(P.widths[h-1]+i)
    return Program(1,inputs,tuple(r+len(S) for r,S in zip(P.widths,sets)),layers)


def random_machine(H,K,seed):
    rng=Random(seed)
    return Program(1,{b:rng.randrange(1<<K) for b in '01'},(K,)*(H-1),
        {h:{(b,i,j):rng.randrange(1<<(2 if h==H else K))
            for b,i,j in product('01',range(K),range(K))} for h in range(2,H+1)})


def uniform(H,w):
    for i in range(H-3):
        w=str(i%2)+w+w
    return w
