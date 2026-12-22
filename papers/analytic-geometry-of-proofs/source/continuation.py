"""Recover Note 12 from sparse observations of final goals only.

Paths are strings over L,R in root to leaf order. An input is the set of
locations carrying rule 1. The empty string names the root.
"""
from collections import Counter
from itertools import product
from functools import cache
import json
from proof_derivatives import rule, require

EMPTY = frozenset()
def words(*groups):
    return tuple(frozenset(g) for g in groups)

def representatives(h):
    if h == 1:
        return words([], [''])
    if h == 2:
        return words([], ['R'], ['', 'L'], ['', 'R'])
    return words([], [''], ['L'*(h-2)+'R'], ['L'*(h-3)+'RR'])

def tests(d):
    """Each triple is (hole path, readout bit, root bit outside the hole)."""
    if d == 0:
        return [('',0,0), ('',1,0)]
    return [('L'*d,0,0), ('L'*d,1,0), ('L'*(d-1)+'R',0,0),
            ('L'*(d-2)+'RL',0,0) if d >= 2 else ('L',1,1)]

def attach(b,x,y):
    return frozenset(([''] if b else []) + ['L'+p for p in x] + ['R'+p for p in y])

def ask(input_word, test):
    prefix, bit, root = test
    return frozenset([prefix+p for p in input_word]+([''] if root else []))

def scan(H, read):
    """The locations are independent of the answers. read returns a two-bit goal."""
    require(H>=5)
    for h in range(2,H+1):
        children=representatives(h-1)
        block={}
        for b,x,y in product(range(2),children,children):
            inp=attach(b,x,y)
            block[inp] = sum(((read(ask(inp,t))>>t[1])&1)<<i for i,t in enumerate(tests(H-h)))
        yield h,block

def plan(H):
    qs=set()
    def add(u):
        qs.add(u)
        return 0
    list(scan(H,add))
    return qs

def combine(weights, table):
    r=0
    for i,z in enumerate(table):
        if weights>>i&1:
            r ^= z
    return r

def recover(H, observed):
    """No calls to the original rules, no internal-state observations."""
    layers={}
    for h,block in scan(H,observed.__getitem__):
        if h < H:
            base=[block[u] for u in representatives(h)]
            to_coord={combine(k,base):k for k in range(16)}
            require(len(to_coord)==16)
        else:
            to_coord={i:i for i in range(4)}
        A=representatives(h-1)
        layers[h]={(b,i,j):to_coord[block[attach(b,x,y)]]
                   for (b,(i,x),(j,y)) in product(range(2),enumerate(A),enumerate(A))}
    return layers

def step(layer,b,x,y):
    out=0
    for (z,i,j),val in layer.items():
        if b==z and (x>>i)&(y>>j)&1:
            out ^= val
    return out

def predict(H,layers,inputs):
    @cache
    def solve(h,w):
        b=int('' in w)
        if h==1:
            return 1<<b
        a,c=[solve(h-1,frozenset(p[1:] for p in w if p.startswith(side))) for side in 'LR']
        return step(layers[h],b,a,c)
    return solve(H,inputs)

@cache
def original(h,w):
    if not h:
        require(not w)
        return 8
    x,y=[original(h-1,frozenset(p[1:] for p in w if p.startswith(side))) for side in 'LR']
    return rule(int('' in w),x,y)

def check_global(H,layers):
    """Every pair consists of original state and inferred coordinates on the SAME word."""
    states=Counter({(rule(b,8,8),1<<b):1 for b in range(2)})
    widths=[len(states)]
    for h in range(2,H+1):
        nxt=Counter()
        for b,(x,u),(y,v) in product(range(2),states,states):
            nxt[rule(b,x,y),step(layers[h],b,u,v)]+=states[x,u]*states[y,v]
        states=nxt
        widths.append(len(states))
    goals=[0]*4
    for (x,v),size in states.items():
        require((x&3)==v)
        goals[v]+=size
    require(sum(goals)==1<<((1<<H)-1))
    return widths,goals

def run(H):
    qs=plan(H)
    observations={u:original(H,u)&3 for u in qs}
    layers=recover(H,observations)
    widths,goals=check_global(H,layers)
    require(all(predict(H,layers,u)==v for u,v in observations.items()))
    return dict(height=H,probes=len(qs),sites=len(set().union(*qs)),
                histogram=dict(sorted(Counter(map(len,qs)).items())),widths=widths,
                goals=goals if H==8 else None)

if __name__=='__main__':
    print(json.dumps([run(H) for H in range(5,13)],indent=2))
