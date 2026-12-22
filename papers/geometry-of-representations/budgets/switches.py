"""The switch family of Note 6. Permutations are zero-based image tuples."""
from itertools import combinations, product
from fractions import Fraction as F
from collections import Counter


def require(check,detail="failed check"):
    if not check:
        raise ArithmeticError(detail)


def mul(a,b):
    return tuple(a[j] for j in b)


def inverse(a):
    z=[0]*len(a)
    for j,k in enumerate(a):
        z[k]=j
    return tuple(z)


def normalize(table):
    """Return normalized table, and relabelings of initial and final colors."""
    n=len(table[0][0])
    b=len(table)
    c=len(table[0])
    require(n>=4 and n%2==0 and b>0 and b%2==0 and c>0)
    require(all(len(row)==c and all(sorted(p)==list(range(n)) for p in row) for row in table))
    left=[mul(inverse(table[0][0]),row[0]) for row in table]
    right=[inverse(p) for p in table[0]]
    norm=[[mul(right[j],mul(p,inverse(left[i]))) for j,p in enumerate(row)]
          for i,row in enumerate(table)]
    return norm,left,right


def classify(table):
    """Short certificate using generators, with early exit on a fixed point."""
    norm,_,_=normalize(table)
    n=len(norm[0][0])
    one=tuple(range(n))
    gens=set(g for row in norm for g in row)-{one}
    if any(mul(g,g)!=one for g in gens):
        return 'order'
    if any(mul(a,b)!=mul(b,a) for a,b in combinations(gens,2)):
        return 'commutation'
    group={one}
    for g in sorted(gens):
        if g in group:
            continue
        layer={mul(g,w) for w in group}
        if any(any(x==i for i,x in enumerate(p)) for p in layer):
            return 'fixed point'
        group.update(layer)
        require(len(group)<=n)
    require(n%len(group)==0)
    orbits=n//len(group)
    return 'attains' if orbits==1 or orbits%2==0 else 'odd orbit count'


def stable_cuts(table):
    """Enumerate all preserved unordered balanced splits, orienting toward 0."""
    norm,_,_=normalize(table)
    n=len(norm[0][0])
    for z in combinations(range(1,n),n//2-1):
        k=frozenset((0,)+z)
        if all(len(k.intersection(g[x] for x in k)) in (0,n//2)
               for row in norm for g in row):
            yield k


def sign_rank(n,cuts):
    pivots={}
    for k in cuts:
        v=[F(1 if i in k else -1) for i in range(n)]
        for i in sorted(pivots):
            if v[i]:
                v=[x-v[i]*y for x,y in zip(v,pivots[i])]
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            pivots[j]=[x/v[j] for x in v]
    return len(pivots)


def exact_weights(table):
    """Construct the split distribution by grouping signs by character.
    Exponential enumeration here is only for small examples.
    """
    norm,_,_=normalize(table)
    gens=sorted(set(g for row in norm for g in row))
    n=len(gens[0])
    cuts=list(stable_cuts(table))
    keys={k:tuple(g[0] in k for g in gens) for k in cuts}
    freq=Counter(keys.values())
    identity=(True,)*len(gens)
    # The number of nontrivial characters realized is h-1 in a good case.
    h=1+len(set(keys.values())-{identity})
    m=n//h
    weights={k:F(m-int(all(key)),(n-1)*freq[key]) for k,key in keys.items()}
    require(sum(weights.values())==1)
    for a,b in combinations(range(n),2):
        require(sum(w for k,w in weights.items() if (a in k)!=(b in k))==F(n,2*(n-1)))
    return weights


def make_table(p):
    one=tuple(range(len(p)))
    return [[one,one],[one,p]]


def edge_components(table):
    norm,_,_=normalize(table)
    n=len(table[0][0])
    halves=list(map(frozenset,combinations(range(n),n//2)))
    graph={}
    for i,row in enumerate(norm):
        for j,g in enumerate(row):
            for k in halves:
                e=(0,i,k)
                f=(1,j,frozenset(g[x] for x in k))
                graph.setdefault(e,set()).add(f)
                graph.setdefault(f,set()).add(e)
    sizes=[]
    seen=set()
    for vertex in graph:
        if vertex in seen:
            continue
        stack=[vertex]
        edges=0
        while stack:
            v=stack.pop()
            if v in seen:
                continue
            seen.add(v)
            edges+=len(graph[v])
            stack.extend(graph[v]-seen)
        sizes.append(edges//2)
    return sorted(sizes)


def greedy_list(n):
    """A word covers an input iff it avoids its forbidden pairing everywhere."""
    words=list(product(range(3),repeat=n))
    cover={}
    for w in words:
        indices=[0]
        for z in w:
            indices=[3*i+j for i in indices for j in range(3) if j!=z]
        cover[w]=sum(1<<i for i in indices)
    remaining=(1<<len(words))-1
    result=[]
    while remaining:
        w=max(words,key=lambda a:(remaining&cover[a]).bit_count())
        require(remaining&cover[w])
        result.append(w)
        remaining &= ~cover[w]
    return result


PAIRS=tuple(frozenset((0,i)) for i in (1,2,3))


def roundtrip(table,block,listing):
    """End-to-end test for four colors, two binary switches, a good table."""
    norm,left,right=normalize(table)
    a,b,c,d=zip(*block)
    first=[left[i][x] for x,i in zip(a,b)]
    last=[right[j][x] for x,j in zip(d,c)]
    pulled=[inverse(norm[i][j])[x] for x,i,j in zip(last,b,c)]
    def covers(word):
        return all((x in PAIRS[l])!=(y in PAIRS[l]) for x,y,l in zip(first,pulled,word))
    idx=next(z for z,w in enumerate(listing) if covers(w))
    # Initial label carries b and the list index. There is no first packet.
    def first_update(a,label):
        b,idx=label
        side=tuple(left[i][x] in PAIRS[l] for x,i,l in zip(a,b,listing[idx]))
        return b,(idx,side)
    # The only middle packet is c.
    def second_update(b,label,c):
        idx,side=label
        bits=tuple(s==(norm[i][j][0] in PAIRS[l])
                   for i,j,l,s in zip(b,c,listing[idx],side))
        return c,(idx,bits)
    def menus(c,label):
        idx,side=label
        return [tuple(z for z in range(4) if (right[j][z] in PAIRS[l])!=s)
                for j,l,s in zip(c,listing[idx],side)]
    y,L=first_update(a,(b,idx))
    z,M=second_update(y,L,c)
    menu=menus(z,M)
    require(all(len(t)==2 for t in menu))
    final_packet=tuple(t.index(w) for t,w in zip(menu,d))
    decoded=tuple(t[i] for t,i in zip(menus(z,M),final_packet))
    return y,z,decoded
