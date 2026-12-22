"""Check the typed chain example by independent evaluation and optimization."""
from itertools import product
import json
from proof_derivatives import require

def join(x,y,ban=False):
    if x is None or y is None or x[1]!=y[0]:return None
    if ban and x==y==(1,1):return None
    return (x[0],y[1])

def example():
    # A fixed binary tree with eight arrows of two possible endpoint types.
    total=0
    best=[17,17]
    for bits in product(range(2),repeat=16):
        arrows=list(zip(bits[::2],bits[1::2]))
        result=(bits[0],bits[-1]) if all(bits[i]==bits[i+1] for i in range(1,15,2)) else None
        first=[join(x,y) for x,y in zip(arrows[::2],arrows[1::2])]
        def finish(a):return join(join(*a[:2]),join(*a[2:]))
        require(finish(first)==result)
        if result is not None:total+=1
        for mode in (0,1):
            z=finish([join(x,y,mode==1 or i==1) for i,(x,y) in enumerate(zip(arrows[::2],arrows[1::2]))])
            if z!=result:
                require(z is None)
                best[mode]=min(best[mode],sum(bits))
    require(total==512 and best==[6,5])
    return dict(assignments=65536,valid=total,first_loss=best)

def all_types(p):
    q=1<<p
    def weight(x):return x.bit_count()
    # All endpoints are reachable and individually testable by matching.
    rows=[(a,b) for a,b in product(range(q),repeat=2)]
    # A pair of equal all-ones transitions at one join forces the four
    # inner endpoint words. Add one neighbor at each nonfree outer end.
    def context(a,b,left,right):
        return left*weight(a)+right*weight(b)
    rho=max(weight(a)+weight(b) for a,b in rows)
    sigma=max(context(a,b,1,1) for a,b in rows)
    pooled=max(min(context(a,b,0,1),context(a,b,1,0)) for a,b in rows)
    require(2*rho+sigma==6*p and 2*rho+pooled==5*p)
    return [p,rho,sigma,pooled]
if __name__=='__main__':
    print(json.dumps(dict(binary=example(),endpoint_costs=[all_types(p) for p in range(1,7)]),indent=2))
