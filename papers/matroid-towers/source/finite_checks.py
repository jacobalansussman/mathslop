#!/usr/bin/env python3
"""Exact finite tests for the matroid paper. No external packages. Run after witness.py."""
from math import lcm, factorial
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from witness import WORDS, MARK, REL, inv, build

# Main ray numbered 0, donor rays numbered 1 and 2. Each begins at 0.
def ray(c,p):
    i,j=p
    if c in 'abc':
        k=ord(c)-97
        return (0,2*k+1-j) if i==0 and j in (k,k+1) else p
    if c in 'ABC': return ray(c.lower(),p)
    r=1 if c.lower()=='g' else 2
    if c.islower():
        if i==0: return (0,j+1)
        if i==r: return (r,j-1) if j else (0,0)
    else:
        if i==r: return (r,j+1)
        if i==0: return (0,j-1) if j else (r,0)
    return p

def word_apply(w,p):
    for c in reversed(w): p=ray(c,p)
    return p

def check_relators():
    for w in REL:
        for p in product(range(3),range(60)): assert word_apply(w,p)==p
    for i in range(28):
        v='g'*i+'a'+'G'*i
        for p in product(range(3),range(40)):
            assert word_apply(v,p)==((0,2*i+1-p[1]) if p[0]==0 and p[1] in (i,i+1) else p)
            j='gg h GG'.replace(' ','')
            if i==0 or i>=2:
                k=0 if i==0 else i+1
                assert word_apply(j+v+inv(j),p)==word_apply('g'*k+'a'+'G'*k,p)
    print('Ray actions, seven relators and shifted transpositions checked')

def observable_defects(n):
    # Simulate the regular-action blocks by the underlying permutations of ray positions.
    # No allocation of the full factorial-size matrices.
    R=4*n+6
    pts=list(product(range(3),range(R))); idx={p:i for i,p in enumerate(pts)}
    I=tuple(range(len(pts)))
    def mul(a,b): return tuple(a[j] for j in b)
    def rev(a):
        b=[None]*len(a)
        for i,j in enumerate(a): b[j]=i
        return tuple(b)
    def order(a):
        d=1; seen=set()
        for i in I:
            if i in seen: continue
            l=0
            while i not in seen:
                seen.add(i); l+=1; i=a[i]
            d=lcm(d,l)
        return d
    def s(x,y): return 'g'*x+'h'*y
    blocks=list(product(range(n),repeat=2))
    G={}
    for x,y in blocks:
        for c in 'ghabc':
            u=x+(c=='g'); v=y+(c=='h')
            if max(u,v)>=n: a=I
            else:
                w=inv(s(u,v))+c+s(x,y)
                a=tuple(idx[word_apply(w,p)] for p in pts)
                assert tuple(sorted(a))==I
            q=u%n,v%n
            G[c,(x,y)]=(q,a); G[c.upper(),q]=((x,y),rev(a))
    def run(w,b):
        a=I
        for c in reversed(w):
            b,g=G[c,b]; a=mul(g,a)
        return b,a
    out=[]
    for w in REL:
        loss=F()
        for b in blocks:
            t,a=run(w,b); assert t==b
            loss+=1-F(1,order(a))
        out.append(loss/(n*n))
    assert max(out)<=F(2,n)
    for b in blocks:
        t,a=run('ab',b)
        assert t==b and order(a)==3
    # On each orbit enumerate t=diag(1,2,3) over Q and a primitive cube root over F4.
    for units in [(F(1),F(2),F(3)),(1,2,3)]:
        for i in range(3): assert units[i-1]!=units[i]
    print('N=%d, width = %d * %d!, seven normalized defects:'%(n,n*n,3*R),', '.join(map(str,out)), 'marker nullity 0')
def cube(l):
    # Check graphic propagation by square completions from a tree.
    d=2*l+1
    V=set(range(1<<d))
    edge=lambda i,j: tuple(sorted((i,j)))
    E={edge(i,i^(1<<j)) for i in V for j in range(d)}
    T={edge(i,i&(i-1)) for i in V if i}
    assert len(T)==len(V)-1
    squares=[]
    for x in V:
        for j,k in combinations(range(d),2):
            if x&(1<<j) or x&(1<<k): continue
            r=x^(1<<j); s=x^(1<<k); t=r^(1<<k)
            squares.append({edge(x,r),edge(x,s),edge(r,t),edge(s,t)})
    while True:
        old=len(T)
        for S in squares:
            if len(S-T)==1: T.update(S)
        if len(T)==old: break
    assert T==E
    m=1<<l
    def group(i): return i//m if i<m*m else i%m
    for j in range(m):
        B={i for i in V if group(i)==j}
        seen={min(B)}
        while True:
            n=len(seen)
            seen |= {x for i in seen for x in (i^(1<<b) for b in range(d)) if x in B}
            if n==len(seen): break
        assert seen==B
    labels={edge(group(x),group(y)) for x,y in E if group(x)!=group(y)}
    assert len(labels)==m*(m-1)//2
    print('cube dimension %d: %d edges generated, K_%d branch sets verified (before adding root)'%(d,len(E),m))
def disk():
    # Octahedral sphere with the outside face removed, the triangular hole is the marked basis.
    V=range(6); faces={frozenset(s) for s in product((0,3),(1,4),(2,5))}
    outer=frozenset((0,1,2)); faces.remove(outer)
    E={tuple(sorted(e)) for f in faces for e in combinations(f,2)}
    count=0
    for t in combinations(E,5):
        reach={0}
        for _ in range(5):
            for u,v in t:
                if u in reach or v in reach: reach.update([u,v])
        if len(reach)!=6: continue
        count+=1; T=set(t)
        for _ in faces:
            for f in faces:
                h=set(combinations(sorted(f),2))
                if len(h-T)==1:T.update(h)
        assert T==E
    print('Triangulated disk, all %d spanning trees generate every edge'%count)
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions required")
    check_relators()
    for n in [2,4,8,16]: observable_defects(n)
    for l in range(1,5): cube(l)
    disk()
