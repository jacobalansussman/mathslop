#!/usr/bin/env python3
"""An explicit coefficient vector for Proposition 3.2 and independent finite tests.
The example is the octahedral sphere with one triangular face removed.
Use Python 3.9+ with assertions. All arithmetic is exact.
"""
import json, random
from collections import Counter
from itertools import product, combinations

def edge(u,v):
    a,b=sorted((u,v))
    return f'e{a}{b}'

def axes(v): return 'b'+str(v%3)
def boundary(t): return sorted(edge(u,v) for u,v in combinations(t,2))

V=list(range(6))
A=['b0','b1','b2']
L=boundary([0,1,2])
faces=sorted(boundary(f) for f in product((0,3),(1,4),(2,5)) if f!=(0,1,2))
E=sorted(set().union(*faces))
points=A+E
sides=[[A[i],A[j]]+[edge(x,y) for x in (i,i+3) for y in (j,j+3)]
       for i,j in combinations(range(3),2)]
lines=[set(l) for l in sides+faces]
assert all(len(c&d)<=1 for c,d in combinations(lines,2))
def target(X):
    if len(X)<=2: return len(X)
    return 2 if any(l.issuperset(X) for l in lines) else 3

def compile_disk(tree,forest):
    # Store coefficients of the right side minus the left side.
    coeff=Counter()
    def add(weight,*S): coeff[tuple(sorted(set(S)))]+=weight
    def pay(new,given):
        add(1,*given,*new)
        add(-1,*given)
    m=len(faces)+1
    add(-m,*A)
    for a in A: add(m-sum(axes(v)==a for v in V),a)
    for e in tree: add(1,e)
    owned=set(tree)
    outputs=[]
    while owned!=set(E):
        for i,F in enumerate(faces):
            missing=set(F)-owned
            if len(missing)==1:
                e=missing.pop()
                pay([e],set(F)-{e})
                outputs.append([i,e])
                owned.add(e)
                break
        else: raise AssertionError('dual tree did not close')
    assert len({i for i,e in outputs})==len(faces)
    for e in E:
        u,v=map(int,e[1:])
        pay([e],[axes(u),axes(v)])
    pay(A,L)
    reached={0,1,2}
    for u,v in forest:
        assert u in reached and v not in reached and edge(u,v) in E
        pay([axes(v)],[axes(u),edge(u,v)])
        reached.add(v)
    assert reached==set(V)
    return {s:w for s,w in sorted(coeff.items()) if w},outputs

def evaluate(c,f): return sum(w*f(S) for S,w in c.items())
def span_rank(vectors):
    basis={}
    for x in vectors:
        while x:
            k=x.bit_length()
            if k not in basis:
                basis[k]=x
                break
            x ^= basis[k]
    return len(basis)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    forest=[(1,3),(2,4),(0,5)]
    vectors=[]
    for tree in combinations(E,len(V)-1):
        reach={0}
        for _ in V:
            for e in tree:
                p=set(map(int,e[1:]))
                if reach&p: reach |= p
        if reach!=set(V): continue
        c,out=compile_disk(tree,forest)
        assert evaluate(c,target)==-1 and sum(map(abs,c.values()))==77
        vectors.append(c)
        if len(vectors)==1:
            export=dict(points=points,lines=[sorted(l) for l in lines],slot_faces=faces,
                        boundary=L,tree=tree,dual_outputs=out,forest=forest,
                        convention='Sum coefficient times rank of subset is nonnegative.',
                        terms=[dict(coefficient=w,subset=list(s)) for s,w in c.items()],
                        target_value=-1,coefficient_norm=77)
            with open('disk_inequality.json','w') as fp: json.dump(export,fp,indent=1)
    assert len(vectors)==384
    rng=random.Random(20261226)
    subsets=set().union(*(v.keys() for v in vectors))
    for trial in range(128):
        width=rng.randrange(1,18)
        blocks={x:[rng.getrandbits(width) for _ in range(rng.randrange(7))] for x in points}
        ranks={S:span_rank(v for x in S for v in blocks[x]) for S in subsets}
        for c in vectors: assert evaluate(c,ranks.__getitem__)>=0
    print('Disk inequalities:',len(vectors),'spanning trees, value -1 and coefficient norm 77,',
          'all pass 128 binary subspace arrangements')

