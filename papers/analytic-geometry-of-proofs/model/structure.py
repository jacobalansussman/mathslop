"""Learn intrinsic widths from final answers on trees with bounded diversity.

A word is written in preorder. A block of height h has 2**h - 1 sites.
Integer vectors are over the binary field, low coordinate first.
"""
from dataclasses import dataclass
from itertools import combinations,product
from math import comb


def check(ok,why='check failed'):
    if not ok:
        raise ArithmeticError(why)


def reduce_vectors(vectors):
    """Return a basis of original indices and coordinates of every vector."""
    pivots={}
    selected=[]
    coords=[]
    for i,v in enumerate(vectors):
        c=0
        while v:
            j=v.bit_length()
            if j not in pivots:
                idx=1<<len(selected)
                pivots[j]=(v,c^idx)
                selected.append(i)
                c=idx
                break
            other,m=pivots[j]
            v^=other
            c^=m
        coords.append(c)
    return selected,coords


def rank(vectors):
    return len(reduce_vectors(vectors)[0])


def subsets(A,k):
    for j in range(1,min(len(A),k)+1):
        yield from combinations(A,j)


def transfer(j,l):
    return sum((-1)**(j-a)*comb(j,a)*comb(2*a*a,l) for a in range(j+1))


def caps(H,K):
    ks=(K,)*(H-1) if isinstance(K,int) else tuple(K)
    check(len(ks)==H-1 and min(ks)>=1)
    return ks


def counts(H,K):
    """One entry per possible size of the exact support at a given height."""
    limits=caps(H,K)+(1,)
    prev={j:comb(2,j) for j in range(1,min(2,limits[0],2**(H-1))+1)}
    yield prev
    for h in range(2,H+1):
        prev={l:sum(n*transfer(j,l) for j,n in prev.items())
              for l in range(1,min(limits[h-1],2**(H-h),2*max(prev)**2)+1)}
        yield prev


def size(H,K):
    return list(counts(H,K))[-1][1]


def blocks(w):
    level=[w]
    out=[]
    while level:
        out.append(set(level))
        level=[t for u in level if len(u)>1 for t in (u[1:1+len(u)//2],u[1+len(u)//2:])]
    return out[::-1]


def diversity(w):
    return max(map(len,blocks(w)))


@dataclass
class Program:
    height: int
    inputs: dict
    widths: tuple
    layers: dict

    def run(self,w):
        def rec(u,h):
            if h==self.height:
                return self.inputs[u]
            mid=len(u)//2+1
            x=rec(u[1:mid],h-1)
            y=rec(u[mid:],h-1)
            z=0
            for (b,i,j),v in self.layers[h].items():
                if b==u[0] and (x>>i)&(y>>j)&1:
                    z ^= v
            return z
        return rec(w,self.height+len(self.widths))


def combine(h,A,parent):
    """Compute the exact bottom quotient from the already reduced upper levels."""
    def profile(a):
        features=[]
        for b,x in product('01',A):
            features.extend((parent.inputs[b+a+x],parent.inputs[b+x+a]))
        bits=max(1,max(parent.inputs.values()).bit_length())
        return sum(z<<(bits*j) for j,z in enumerate(features))
    idx,c=reduce_vectors(map(profile,A))
    B=[A[i] for i in idx]
    table={(b,i,j):parent.inputs[b+B[i]+B[j]]
           for b,i,j in product('01',range(len(B)),range(len(B)))}
    return Program(h,dict(zip(A,c)),(len(B),)+parent.widths,{h+1:table,**parent.layers})


def learn(H,K,read):
    """The upper bound K need not be tight. Return a minimal program and audit."""
    check(H>=2)
    limits=caps(H,K)
    answers={}
    memo={}
    split_count=0

    def solve(h,A):
        nonlocal split_count
        if (h,A) in memo:
            return memo[h,A]
        copies=1<<(H-h)
        if h==H:
            for u in A:
                if u not in answers:
                    answers[u]=read(u)
                    check(isinstance(answers[u],int) and answers[u]>=0)
            return Program(h,{u:answers[u] for u in A},(),{})
        limit=limits[h-1]
        if copies>limit and len(A)>limit:
            split_count+=1
            # Each independent restricted alphabet certifies a true independent set.
            # A full basis remains observable when all positions use that basis.
            independent={}
            for U in subsets(A,limit):
                child=solve(h,U)
                if child.widths[0]==len(U):
                    independent[U]=child
            if not independent:
                result=Program(h,dict.fromkeys(A,0),(0,)*(H-h),
                               {i:{} for i in range(h+1,H+1)})
            else:
                B=max(independent,key=len)
                ref=independent[B]
                inputs=dict(ref.inputs)
                for x in A:
                    if x in inputs:
                        continue
                    inputs[x]=0
                    for i,a in enumerate(B):
                        exchange=tuple(sorted(B[:i]+B[i+1:]+(x,)))
                        if exchange in independent:
                            inputs[x]^=ref.inputs[a]
                result=Program(h,inputs,ref.widths,ref.layers)
        else:
            above=tuple(b+x+y for b,x,y in product('01',A,A))
            result=combine(h,A,solve(h+1,above))
        memo[h,A]=result
        return result

    result=solve(1,('0','1'))
    check(len(answers)==size(H,K),'experiment count')
    check(all(t<=k for t,k in zip(result.widths,limits)),'inconsistent with cap')
    return result,dict(queries=len(answers),splits=split_count,subproblems=len(memo))


def all_words(H):
    n=2**H-1
    return (format(i,'0%db'%n) for i in range(1<<n))


def learn_union(H,profiles,read):
    """Fixed nonadaptive union of all requested lists. Replay each rectangular learner.

    Invalid ceilings may fail their dimension check or fit only part of the
    observations. A valid one is guaranteed when the union promise holds.
    """
    answers={}
    def ask(w):
        if w not in answers:
            answers[w]=read(w)
        return answers[w]
    candidates=[]
    for k in profiles:
        try:
            learner,_=learn(H,k,ask)
            candidates.append(learner)
        except ArithmeticError as e:
            if str(e)!='inconsistent with cap':
                raise
    for candidate in candidates:
        if all(candidate.run(w)==y for w,y in answers.items()):
            return candidate,len(answers)
    raise ArithmeticError('no profile fits the observations')
