"""Small independent checks for Structural Rigidity and Phase Transitions.
Python 3.11+. Only the last calculation uses Decimal approximations.
"""
from itertools import combinations, product
from math import prod
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import json


def require(test, why='check failed'):
    if not test:
        raise ArithmeticError(why)


def subsets(X):
    return [s for k in range(1, len(X)+1) for s in combinations(X,k)]


def mode(h,j):
    """One tag of the example. Distinct tags use disjoint alphabets on every axis."""
    alph=[range(2) for _ in range(h+1)]
    alph[j]=range(3)
    if j>1:
        alph[j-1]=range(1)
    return {x for x in product(*alph) if x[j]!=2 or x[0]==0}


def maximal_boxes(edges):
    # Enumerate all projections onto the first m-1 axes. On the last axis,
    # take the full common neighborhood. Test maximality on every axis.
    alph=[tuple(sorted(v)) for v in map(set,zip(*edges))]
    families=[subsets(A) for A in alph[:-1]]
    for head in product(*families):
        last=tuple(y for y in alph[-1] if all(x+(y,) in edges for x in product(*head)))
        if not last:
            continue
        rect=head+(last,)
        links=[]
        for i,S in enumerate(alph):
            for y in set(S)-set(rect[i]):
                arm=rect[:i]+((y,),)+rect[i+1:]
                den=prod(map(len,arm))
                num=sum(x in edges for x in product(*arm))
                if num:
                    links.append((i,num,den))
        if all(n<d for i,n,d in links):
            yield rect,links


def hierarchy(h):
    # A maximal extension of a tight box preserves its positive-price sides.
    # Recover best link fractions also after fixing zero-price sides below.
    modes=[mode(h,j) for j in range(1,h+1)]
    require(sum(map(len,modes))==5*2**(h-1)+(h-1)*5*2**max(0,h-2))
    boxes=[list(maximal_boxes(g)) for g in modes]
    J=set(range(h+1))
    steps=[]
    while True:
        touched={}
        tight=0
        for tag,group in enumerate(boxes):
            for A,unused in group:
                sz=prod(len(A[i]) for i in J)
                require(sz<=2**len(J))
                if sz!=2**len(J):
                    continue
                tight+=1
                # Unique projected log-size vector at all-ones weights
                # gives a relative-interior normal in this coordinate face.
                require(all(len(A[i])==2 for i in J))
                if not unused:
                    continue
                for i,n,d in unused:
                    if i not in J:
                        continue
                    cols={x[i] for x in modes[tag]}-set(A[i])
                    for y in cols:
                        counts={}
                        for x in product(*(A[:i]+((y,),)+A[i+1:])):
                            z=tuple(x[l] for l in range(h+1) if l not in J)
                            counts[z]=counts.get(z,0)+int(x in modes[tag])
                        f=F(max(counts.values()),2**(len(J)-1))
                        if f:
                            touched[i]=max(touched.get(i,0),f)
        require(tight>0)
        if not touched:
            break
        require(len(touched)==1 and next(iter(touched.values()))==F(1,2))
        steps.append(next(iter(touched)))
        J-=set(touched)
    require(steps==list(range(1,h+1)) and J=={0})
    return dict(depth=h,tuples=sum(map(len,modes)),maximal_boxes=sum(map(len,boxes)),removed=steps)


def parity(m):
    even={x for x in product(range(2),repeat=m) if sum(x)%2==0}
    free={x for x in product(range(2),repeat=m) if sum(x[:-1])%2==0}
    require(len(even)==len(free)==2**(m-1))
    count=0
    # Uniformity on maximal subsets implies uniformity on smaller subsets.
    for I in combinations(range(m),m-2):
        for G in [even,free]:
            counts={}
            for x in G:
                y=tuple(x[i] for i in I)
                counts[y]=counts.get(y,0)+1
            require(len(counts)==2**(m-2) and set(counts.values())=={2})
        count+=1
    def last_fiber(G):
        return max(sum((x[:-1]+(a,)) in G for a in range(2)) for x in G)
    require((last_fiber(even),last_fiber(free))==(1,2))
    return count


def finite_block():
    # At n=2 and a one-bit list for each output, independently enumerate
    # all list pairs for ternary unequal colors and all triples for parity.
    maxima=[]
    for q,m in [(3,2),(2,3)]:
        words=tuple(product(range(q),repeat=2))
        tuples=list(product(words, repeat=m))
        allowed={p for p in tuples if all((a[0]!=a[1] if q==3 else sum(a)%2==0) for a in zip(*p))}
        lists=list(combinations(words,2))
        best=max(sum(x in allowed for x in product(*S)) for S in product(lists,repeat=m))
        maxima.append(dict(alphabet=q,coordinates=m,legal=len(allowed),boxes=len(lists)**m,best=best))
    require([r['best'] for r in maxima]==[4,4])
    return maxima


def entropy(row):
    return -sum(p*p.ln()/D(2).ln() for p in row if p)


def mixture(ss):
    # Directly compute the weighted entropies of a concrete repair.
    tol=D("1e-60")
    h=len(ss)
    m=[D(1)]
    tc=D(0)
    gain=[D(0)]*(h+1)
    for j,s in enumerate(ss,1):
        q={}
        for x in mode(h,j):
            p=D(1)/2
            for i in range(1,h+1):
                if j>1 and i==j-1:
                    continue
                if i!=j or x[0]==1:
                    p/=2
                else:
                    p*=2*s if x[i]==2 else (1-2*s)/2
            q[x]=p
        require(abs(sum(q.values())-1)<tol)
        margins=[entropy([sum(v for x,v in q.items() if x[i]==a)
                           for a in range(3)]) for i in range(h+1)]
        for i,v in enumerate(margins):
            gain[i]+=m[-1]*(v-1)
        tc+=m[-1]*(sum(margins)-entropy(q.values()))
        s_gain=entropy([s,1-s])-s
        require(abs(margins[j]-1-s_gain)<tol)
        if j<h:
            m.append(m[-1]*s_gain)
    require(all(abs(v)<tol for v in gain[:-1]) and gain[-1]>0 and tc>0)
    return dict(s=[str(v) for v in ss],target=str((gain[-1]/sum(m)).quantize(D('1e-45'))),
                feasible_cost=str((tc/sum(m)).quantize(D('1e-45'))))


if __name__=='__main__':
    getcontext().prec=76
    print(json.dumps(dict(hierarchy=[hierarchy(k) for k in range(1,8)],
                    parity_subsets=sum(parity(m) for m in range(3,11)),
                    block=finite_block(),example=mixture(list(map(D,['1e-30','0.026','0.156'])))),indent=2))
