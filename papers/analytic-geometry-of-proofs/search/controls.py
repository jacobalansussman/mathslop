"""Separate controls for the obstruction and the hidden degrees of freedom."""
from itertools import product
from learner import ZERO, require
from batches import plan, strings
from laboratory import oracle, machine


def spikes(H):
    # Pair the original and altered width-two systems, retaining minimum cost.
    # Canonical all-left address suffices by relabeling.
    states={((1,0),(1,0)):0, ((0,1),(0,1)):1}
    def join(b,c,o,alter):
        z=(1-b)*c[0]*o[0] ^ (alter*b*c[1]*o[1])
        return z, (1-b)*c[1]*o[0]
    for h in range(2,H+1):
        nxt={}
        for b,(u,v),(x,y) in product((0,1),states,states):
            cost=b+states[u,v]+states[x,y]
            pair=join(b,u,x,0),join(b,v,y,int(h==2))
            nxt[pair]=min(nxt.get(pair,cost),cost)
        states=nxt
    return min(cost for (x,y),cost in states.items() if x[1]!=y[1])


def directions(H=8):
    # Independently toggle each free bit, solving for bit 15.
    # Compare every one-switch signal and all entries of the Note 1 list.
    single=[frozenset([p]) for d in range(H) for p in strings(d)]
    fixed=sorted(plan(H),key=lambda w:(len(w),sorted(w)))
    read=oracle(H,machine(H))
    base=[read(w) for w in fixed]
    patterns=set()
    for h,j,k in product(range(4,H),range(3),range(15)):
        forms=[0]*3
        forms[j]=(1<<k) | ((int(k in (5,7,13)))<<15)
        changed=oracle(H,machine(H,noise={h:forms}))
        require(changed(ZERO)==read(ZERO))
        require(all(changed(w)==read(w) for w in single))
        pattern=tuple(changed(w)^v for w,v in zip(fixed,base))
        require(any(pattern) and pattern not in patterns)
        patterns.add(pattern)
    require(len(patterns)==45*(H-4))
    return len(patterns)


def controls():
    for h in range(3,41):
        require(spikes(h)==4)
    return dict(minimum_spike_change=4,spike_heights=[3,40],free_bit_directions=directions())


if __name__=='__main__':
    print(controls())
