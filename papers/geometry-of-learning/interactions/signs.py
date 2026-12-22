"""Adaptive sign-only discovery. The learner sees only n and an exact value oracle.
Mask bits name the coordinates set to minus. The order and coefficient count are unknown.
"""
from collections import Counter,deque
from random import Random
from math import comb
from learner import require

def subsets(a):
    x=a
    while x:
        yield x
        x=(x-1)&a
    yield 0

def learn(n,oracle):
    L=(n-1).bit_length()
    bits=[sum(1<<j for j in range(n) if (j>>b)&1) for b in range(L)]
    cache={0:oracle(0)}
    terms={0:cache[0]}
    work=deque([0])
    visited={}
    while work:
        T=work.popleft()
        start=T.bit_length()
        sign={U:(-1)**((T^U).bit_count()) for U in subsets(T)}
        for U in sign:require(U in cache)
        seen=set()
        def test(B):
            seen.add(B)
            # Proper subset queries have been made at ancestors in the support.
            if T|B not in cache:cache[T|B]=oracle(T|B)
            for U in sign:require(U|B in cache)
            return sum(s*(cache[U|B]-cache[U]) for U,s in sign.items())
        def walk(l,h):
            if h<=start or l>=n:return
            mid=(l+h)//2
            if l<start:
                walk(l,mid);walk(mid,h);return
            B=((1<<min(h,n))-1)^((1<<l)-1)
            val=test(B)
            if h-l==1:
                if val:
                    terms[T|B]=val
                    work.append(T|B)
                return
            # For every reached interval record all masks for subset reuse.
            more=[test(B&b) for b in bits]
            if val or any(more):walk(l,mid);walk(mid,h)
        walk(0,1<<L)
        visited[T]=len(seen)
    bound=1+len(terms)*(1+4*L)*(1+L)
    require(len(cache)<=bound)
    return terms,len(cache)

def score(n,edges):
    return lambda a:sum(c for E,c in edges.items() if (a&E) in (0,E))
def direct(edges):
    out={0:sum(edges.values())}
    for E,c in edges.items():
        for S in subsets(E):
            if S:
                out[S]=out.get(S,0)+c*((-1)**S.bit_count()+int(E==S))
    return {S:a for S,a in out.items() if S==0 or a}
def tests():
    rng=Random(18701); small=wide=0
    # Exhaust all simple systems on four indices, including singleton rows.
    for x in range(1<<15):
        E={i+1:1 for i in range(15) if x>>i&1}
        result,q=learn(4,score(4,E))
        require(result==direct(E))
        small+=1
    for n in (5,7,13,23,41):
        for _ in range(36):
            E=Counter()
            for i in range(rng.randrange(1,10)):
                E[sum(1<<j for j in rng.sample(range(n),rng.randint(1,min(7,n))))]+=rng.randint(1,5)
            result,q=learn(n,score(n,E))
            require(result==direct(E))
            wide+=1
    sample=[]
    for n in (32,64,128,256,512,1024,2048,4096):
        # Eight disjoint hidden triples, plus an unknown affine change of scale.
        idx=rng.sample(range(n),24)
        E={sum(1<<j for j in idx[t:t+3]):1 for t in range(0,24,3)}
        f=score(n,E)
        result,q=learn(n,lambda S:225+65536*f(S))
        expected={S:65536*c for S,c in direct(E).items()}
        expected[0]+=225
        require(result==expected)
        sample.append(dict(n=n,terms=len(result),queries=q,dense=comb(n,2)))
    return dict(exhaustive=small,additional=wide,triples=sample)

if __name__=='__main__':
    import json
    print(json.dumps(tests(),indent=2))
