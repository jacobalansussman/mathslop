#!/usr/bin/env python3
"""A finite width-three near-representation. Run after witness.py.
Use only the standard library. No floating-point arithmetic.
"""
from itertools import product
from collections import Counter
import json, math, random
from witness import build, REL, MARK, inv
P=2147483647
assert all(P%i for i in range(2,math.isqrt(P)+1))
# Monomial 3 by 3 matrices. Column i has its nonzero entry at row perm[i].
I=((0,1,2),(1,1,1))
def mul(A,B):
    p,a=A; q,b=B
    return ((p[q[0]],p[q[1]],p[q[2]]),
            (a[q[0]]*b[0]%P,a[q[1]]*b[1]%P,a[q[2]]*b[2]%P))
def inverse(M):
    p,a=M
    q=tuple(p.index(i) for i in range(3))
    return q,tuple(pow(a[j],-1,P) for j in q)
def defect(M):
    # rank(M-I) from permutation cycles. Each cycle contributes one fixed vector
    # if and only if its product of weights is 1.
    p,a=M
    i,j,k=a
    if p==I[0]: return 3-(i==1)-(j==1)-(k==1)
    if p[0]==0: return 3-(i==1)-(j*k%P==1)
    if p[1]==1: return 3-(j==1)-(i*k%P==1)
    if p[2]==2: return 3-(k==1)-(i*j%P==1)
    return 3-(i*j*k%P==1)
def direct_rank(M):
    p,a=M
    R=[[(a[j] if p[j]==i else 0)-int(i==j) for j in range(3)] for i in range(3)]
    r=0
    for k in range(3):
        for h in range(r,3):
            if R[h][k]%P: break
        else: continue
        R[h],R[r]=R[r],R[h]
        t=pow(R[r][k],-1,P)
        for i in range(r+1,3):
            R[i]=[(R[i][j]-R[i][k]*t*R[r][j])%P for j in range(3)]
        r+=1
    return r

def test():
    V,E,T,miss,exc=build()
    M={x:(p,I[1]) for x,p in zip('abcgh',[(1,0,2),(0,2,1),(1,0,2),(2,1,0),(2,1,0)])}
    M['t']=(I[0],(1,2,3))
    for x in list(M): M[x.upper()]=inverse(M[x])
    def value(w):
        m=I
        for c in w: m=mul(m,M[c])
        return m
    assert [defect(value(w)) for w in REL+(MARK,)]==[0,0,0,0,0,1,0,3]
    rng=random.Random(20261226)
    scalar={v:rng.randrange(1,P) for part in V for v in part}
    with open('matroid.json') as f: obj=json.load(f)
    index={s:i for i,s in enumerate(obj['points'])}
    dependent={tuple(sorted(l)) for l in obj['lines_of_size_at_least_three'] if len(l)==3}
    gains=[]
    for side in E:
        G={}
        for (u,v),word in side.items():
            p,a=value(word); k=scalar[v]*pow(scalar[u],-1,P)%P
            G[index[u+'~'+v]]=p,tuple(j*k%P for j in a)
        for i,A in G.items():
            B=inverse(A)
            for j,C in G.items():
                if j<i: assert direct_rank(mul(B,C))==3
        gains.append(G)
    counts=Counter(); exceptions=[]
    for i,A in gains[0].items():
        for j,B in gains[1].items():
            BA=mul(B,A)
            for k,C in gains[2].items():
                H=mul(C,BA); r=defect(H)
                if r!=3 or (i+7*j+19*k)%149==0: assert r==direct_rank(H)
                counts[6+r]+=1
                target=0 if (i,j,k) in dependent else 3
                if r!=target: exceptions.append(((i,j,k),6+r,6+target))
    u,y,z=exc['w5']
    expected=tuple(index[s+'~'+t] for s,t in [(u,y),(y,z),(z,u)])
    assert exceptions==[(expected,7,6)],exceptions[:10]
    assert sum(counts.values())==2055375
    print('Explicit monomial test over F_%d, transversal ranks'%P,sorted(counts.items()))
    print('Only exceptional subset (indices, rank, target)',exceptions[0])
    # The three diagonal weights 1,omega,omega^2 in F4 are represented as two-bit integers.
    # Verify the same word-level test in characteristic two by direct column-span enumeration.
    def f4(a,b):
        return 0 if not a or not b else (1,2,3)[((a-1)+(b-1))%3]
    def testword(w):
        def vector(x):
            b=list(x)
            for s in w[::-1]:
                if s in 'tT': b=[f4(y,q) for y,q in zip(b,(1,2,3) if s=='t' else (1,3,2))]
                else: b=[b[h] for h in M[s][0]] # all remaining generators involutory
            return tuple(y^q for y,q in zip(x,b))
        count=len(set(vector(x) for x in product(range(4),repeat=3)))
        return [1,4,16,64].index(count)
    ranks=[testword(w) for w in REL+(MARK,)]
    assert ranks==[0,0,0,0,0,1,0,3]
    print('F4 ranks of word differences',ranks)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    test()

