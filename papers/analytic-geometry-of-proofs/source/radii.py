"""Exact rank tests and nearest witnesses for Note 1. Little-endian F2 vectors."""
from itertools import product
from collections import Counter
from functools import cache
import json
from continuation import rule, original, representatives, attach, tests, EMPTY, require

def dot(x,y):
    return (x&y).bit_count()&1

def basis(examples):
    piv={}
    for z,cost in sorted(examples,key=lambda z:z[1]):
        w=z
        while w:
            p=w.bit_length()
            if p not in piv:
                piv[p]=w
                yield z,cost
                break
            w ^= piv[p]

def profile(rows,cols):
    return tuple(x[1] for x in basis(
        (sum(dot(x,y)<<i for i,(y,_) in enumerate(cols)),c) for x,c in rows))

LEAF=((8,0),)
OUT=((1,0),(2,0))
FULL=tuple((1<<i,0) for i in range(4))

@cache
def grow(A):
    return tuple(basis((rule(b,x,y),i+j+b) for (x,i),(y,j),b in product(A,A,range(2))))

@cache
def pull(side,v,b,y):
    return sum(dot(v,rule(b,*((1<<i,y) if side=='L' else (y,1<<i))))<<i for i in range(4))

@cache
def down(C,A,side):
    return tuple(basis((pull(side,v,b,y),i+j+b)
                       for (v,i),(y,j),b in product(C,A,range(2))))

def messages(H):
    reach=[LEAF]
    for _ in range(H):
        reach.append(grow(reach[-1]))
    return reach

def thresholds(H):
    A=messages(H)
    here={'':OUT}
    costs=Counter()
    shared=[]
    right=[]
    for h in reversed(range(1,H+1)):
        nxt={p+s:down(c,A[h-1],s) for p,c in here.items() for s in 'LR'}
        pooled=tuple(basis(v for cols in here.values() for v in cols))
        rho=max(profile(A[h],pooled))
        sigma=max(profile(pooled,A[h]))
        shared.append((h,rho,sigma))
        for path,c in here.items():
            expected=2 if h==1 or h==H else 4
            require(len(profile(A[h],c))==expected)
            i=max(profile(c,A[h]))
            j,k=[max(profile(A[h-1],nxt[path+s])) for s in 'LR']
            costs[1+j+k+i]+=1
            if h>=3 and 'L' not in path:
                right.append(i)
                require(i==(len(path)+1)//2)
        here=nxt
    tied=max(1+2*max(cost for _,cost in A[h-1])+s for h,r,s in shared)
    require(tied==5 and max(costs)==5+(H-2)//2)
    return dict(height=H,tied=tied,untied=max(costs),
                node_orders=dict(sorted(costs.items())),right_depths=right)

def finite_checks():
    A=messages(8)
    # Cost-filtered spans for siblings of every height >=3 are equivalent.
    require([c for v,c in A[3]]==[0,1,1,1])
    require(A[4]==A[5] or A[4]==A[6])
    B=A[3]
    require(B[0]==(10,0) and [c for _,c in grow(B)]==[0,1,1,1])
    require(grow(B)[0]==(10,0))
    for h in range(2,8):
        rows=[original(h,x) for x in representatives(h)]
        require(len(list(basis((v,0) for v in rows)))==4)
    # The default right-hole map kills its own image on differences.
    M=[rule(0,10,x) for x in range(8)]
    require(set(M)=={0,7} and M[1]==M[7]==0)
    require(all(rule(0,x,10)==y for x,y in [(10,10),(14,9),(9,14),(13,13)]))
    def restrictions(d):
        cols=[]
        for path,i,b in tests(d):
            v=1<<i
            for j,side in enumerate(path):
                v=pull(side,v,b if j==0 else 0,10)
            cols.append(v)
        require(len(list(basis((v,0) for v in cols)))==4)
        return cols
    require(restrictions(2)==restrictions(4) and restrictions(3)==restrictions(5))
    require([pull('L',v,0,10) for v in (1,2,4,12,9)]==[4,12,1,9,12])
    # Every ordered pair of upper path directions gives full span at cost one.
    table={}
    for name,Z in [('output',OUT),('full',FULL)]:
        for length in [1,2]:
            for path in product('LR',repeat=length):
                C=Z
                for side in path:C=down(C,B,side)
                require(len(C)==4 and max(i for v,i in C)==1)
                table[name+'_'+''.join(path)]=[i for v,i in C]
    for side in 'LR':
        C=down(FULL,A[2],side)
        require(len(C)==4 and max(i for v,i in C)<=1)
        C=down(FULL,A[1],side)
        require(len(profile(C,A[1]))==2 and max(profile(C,A[1]))<=1)
    return dict(context_masks=[restrictions(i) for i in (1,2,3)],path_costs=table)

def alternative(H,shared):
    # Exact min-plus recurrence for the first difference from the reference.
    # Each dictionary records one cheapest common input for a pair of states.
    @cache
    def pairs(h,active):
        if h==0:return {(8,8):EMPTY}
        S={}
        for b,((x,u),l),((y,v),r) in product(range(2),
                pairs(h-1,active and shared).items(),pairs(h-1,active).items()):
            tweak=int(h==3 and active and b and bool(u&4) and bool(v&4))
            key=(rule(b,x,y),rule(b,u,v)^tweak)
            z=attach(b,l,r)
            if key not in S or len(z)<len(S[key]):S[key]=z
        return S
    distance,w,x,y=min((len(z),sorted(z),x&3,y&3)
                        for (x,y),z in pairs(H,True).items() if x&3!=y&3)
    require(distance==(5 if shared else 5+(H-2)//2))
    return dict(height=H,shared=shared,distance=distance,positions=w,goals=[x,y])

if __name__=='__main__':
    print(json.dumps(dict(checks=finite_checks(),profiles=[thresholds(h) for h in range(5,13)],
                          witnesses=[alternative(h,s) for h in range(5,13) for s in (True,False)]),indent=2))
