#!/usr/bin/env python3
"""Reconstruct the rank-three witness, its lines and all local constraints.
Requires Python 3.9+ and no external modules. Run without -O.
Column vectors, rightmost letter first. Upper case is inverse.
"""
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import json

REL = ('aa','ababab','acAC','gaGB','gbGC','ghGHA','haHB')
MARK = 'abtBAT'
WORDS = REL+(MARK,)
def inv(w): return w.swapcase()[::-1]
def red(w):
    out=[]
    for c in w:
        if out and out[-1]==c.swapcase(): out.pop()
        else: out.append(c)
    return ''.join(out)

def build(words=WORDS):
    letters=sorted(set(''.join(words).lower()))
    assert words and all(len(w)>=2 and w.isalpha() and w.isascii() for w in words)
    slots={x:max(w.lower().count(x) for w in words) for x in letters}
    v=[set(),set(),set()]
    links={}
    paths={}
    wheels={}
    def add(u,b,word=''):
        assert (u,b) not in links
        v[0].add(u); v[1].add(b); links[u,b]=word
    def wheel(z,L,R,skip=None):
        assert z not in wheels
        wheels[z]=(set(L),set(R),skip)
        v[2].add(z)
    sides=defaultdict(list)
    for x,k in slots.items():
        names=['y_'+x+str(i) for i in range(k)]
        for y in names:
            add('A',y,x)
            add('B',y)
        wheel('sync_'+x,['A','B'],names)
    for j,w in enumerate(words):
        m=len(w)
        assert m>=2
        p=['p%d_%d'%(j,i) for i in range(m)]
        seen=Counter(); Y=[]
        for i,c in enumerate(w):
            x=c.lower(); y='y_'+x+str(seen[x]); seen[x]+=1; Y.append(y)
            u,b=p[i],p[(i+1)%m]
            if c.isupper(): u,b=b,u
            sides[y,'A'].append(u); sides[y,'B'].append(b)
            add(u,y,x); add(b,y)
        assert len(set(Y))==m
        wheel('w%d'%j,p,Y,(p[-1],Y[-1]))
        paths[j]=(p,Y)
    for u in sorted(v[0]): add(u,'O')
    for (y,s),ps in sorted(sides.items()): wheel('eq_'+y+'_'+s,[s]+ps,[y,'O'])
    v=list(map(sorted,v))
    assert not set(v[0])&set(v[1]) and not (set(v[0])|set(v[1]))&set(v[2])
    # Orient 01, 12, 20. A table X on 01 has gain X^(-1).
    edges=[{}, {}, {}]
    edges[0]={e:inv(x) for e,x in links.items()}
    exceptions={}
    for z,(L,R,skip) in sorted(wheels.items()):
        # Labels C_u, D_y satisfy C_u D_y = X_uy for each tree edge.
        graph={(u,y) for u in L for y in R if (u,y) in links}
        if z.startswith('w'):
            assert len(L)==len(R) and len(graph)==2*len(L)
            assert all(sum(t in e for e in graph)==2 for t in L|R)
        else: assert len(graph)==len(L)*len(R)
        assert skip is None or skip in graph
        C={min(L):''}; D={}
        while len(C)+len(D)<len(L)+len(R):
            old=len(C)+len(D)
            for u,y in sorted(graph):
                if (u,y)==skip: continue
                if u in C: D.setdefault(y,red(inv(C[u])+links[u,y]))
                if y in D: C.setdefault(u,red(links[u,y]+inv(D[y])))
            assert old<len(C)+len(D)
        for u,y in graph:
            if (u,y)!=skip: assert red(C[u]+D[y])==links[u,y]
            else: exceptions[z]=(u,y,z)
        edges[1].update({(y,z):d for y,d in D.items()})
        edges[2].update({(z,u):c for u,c in C.items()})
    triples={(u,y,z) for u,y in edges[0] for z in v[2] if (y,z) in edges[1] and (z,u) in edges[2]}
    for u,y,z in triples:
        a=red(edges[2][z,u]+edges[1][y,z]+edges[0][u,y])
        if exceptions.get(z)==(u,y,z):
            w=words[int(z[1:])]
            assert a==red(inv(w[:-1])+inv(w[-1])), (a,z)
        else: assert a==''
    missing=exceptions['w'+str(len(words)-1)]
    return v,edges,triples,missing,exceptions

def audit(words=WORDS,filename='matroid.json',exhaustive=True):
    v,E,T,miss,exc=build(words)
    V=[len(p) for p in v]; sizes=[len(e) for e in E]
    side=[sorted(e) for e in E]
    names=['B0','B1','B2']
    ids={}
    for i,es in enumerate(side):
        for u,y in es:
            ids[u,y]=len(names); names.append(u+'~'+y)
    lines=[[i,(i+1)%3]+[ids[e] for e in side[i]] for i in range(3)]
    lines += [[ids[u,y],ids[y,z],ids[z,u]] for u,y,z in sorted(T-{miss})]
    seen=set()
    for l in lines:
        assert len(l)==len(set(l))>=3
        for p in combinations(sorted(l),2):
            assert p not in seen
            seen.add(p)
    # All circuit lines join the axes. Sparse lists omit ordinary two-point lines.
    n=len(names); assert len(set(names))==n
    # Detection of an unmatched vertex scalar. Enumerate every transversal.
    aligned=0; total=0
    for (u,y),(b,z),(c,d) in (product(*side) if exhaustive else ()):
        total+=1
        if u==d and y==b and z==c:
            aligned+=1
            assert (u,y,z) in T
    if exhaustive: assert aligned==len(T)
    else: aligned=len(T); total=sizes[0]*sizes[1]*sizes[2]
    bases=comb(n,3)-sum(comb(len(l),3) for l in lines)
    print('word lengths',list(map(len,words)),'total',sum(map(len,words)))
    print('parts',V,'sides (edges only)',sizes,'ground',n)
    print('transversals',total,'aligned',aligned,'missing',miss)
    print('nontrivial lines',len(lines),'ordinary lines',comb(n,2)-len(seen),'bases',bases)
    alphabet=set(''.join(words).lower())
    slots=sum(max(w.lower().count(x) for w in words) for x in alphabet)
    assert n==5+7*sum(map(len,words))+9*slots+2*len(alphabet) and len(exc)==len(words)
    if words==WORDS: assert n==388
    data=dict(rank=3,points=names,lines_of_size_at_least_three=lines,
              marked_basis=[ids[miss[0],miss[1]],ids[miss[1],miss[2]],ids[miss[2],miss[0]]],
              note="Indices start at zero. All remaining pairs are ordinary lines.")
    with open(filename,'w') as f: json.dump(data,f,indent=1)
    return data
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions required")
    audit()
