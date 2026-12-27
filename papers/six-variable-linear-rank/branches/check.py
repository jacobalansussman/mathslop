"""Exact arithmetic for the cyclic cone and the compatibility obstruction. Run from this folder."""
from fractions import Fraction
from pathlib import Path
from itertools import permutations, combinations
import json
from enumerate_cone import norm, dot, rank, DD
from extra import T1, special
import model as m
from paths import ordered
from fork import rho
if not __debug__:raise RuntimeError('Assertions must be enabled.')
def read(p):return json.loads(Path(p+'.json').read_text())
E=63
K=(1,3,5,9,7,11,13,21,15,23,27,31,63)
rot=m.group('C',6)
reflection=tuple(sum(1<<(-j%6) for j in range(6) if s>>j&1)for s in range(64))
def dual(h):
    return [h[E^s]-h[E]+sum(h[1<<j]for j in range(6)if s>>j&1)for s in range(64)]
def expand(x):
    assert len(x)==13
    return [0]+[x[K.index(min(g[j]for g in rot))]for j in range(1,64)]
def sym(h):return norm([sum(h[g[i]]for g in rot)for i in K])
def dual_form(f):
    return tuple(dot(f,dual([int(s==t)for s in range(64)])[1:])for t in range(1,64))
def cuts(f):
    w=list(f)
    for _ in range(2):
        yield tuple(w)
        yield tuple(dot(w,[dual(expand([int(t==s)for t in K]))[j]for j in K])for s in K)
        w[5],w[6]=w[6],w[5]
def rankmod(columns,p):
    B={}
    for v in columns:
        a=[z%p for z in v]
        for j in range(len(a)):
            if not a[j]:continue
            if j not in B:
                b=pow(a[j],-1,p)
                B[j]=[z*b%p for z in a]
                break
            a=[(v-a[j]*u)%p for v,u in zip(a,B[j])]
    return len(B)
def realize(p,d,A):
    assert p in (2,5,101) and len(A)==6
    assert all(len(v)==d and all(type(z)==int for z in v) for a in A for v in a)
    h=[rankmod((v for j,a in enumerate(A)if s>>j&1 for v in a),p)for s in range(64)]
    assert h[-1]==d
    return h
def examples():
    D=read('D-matrices')
    X=read('seeds')
    assert len(X)==26 and len(D)==72
    V=set()
    for s,d,A in D:
        h=realize(101,d,A)
        assert min(h[1:])>0
        V.add(sym(h))
    assert len(V)==72 and all(x[5]==x[6] for x in V)
    print('72 dihedral constructions checked.')
    for i,(p,d,A) in enumerate(X,1):
        h=realize(p,d,A)
        assert sym(h)[5]!=sym(h)[6]
        for g in (h,dual(h)):
            V.add(sym(g))
            V.add(sym([g[s]for s in reflection]))
    print('26 further matrices checked. Candidate tables including one redundant seed:',len(V))
    assert (0,)*13 not in V
    return V
def prove(c,terms,f):
    R=list(c.rows)
    assert len(f)==c.n
    assert all(type(i)==type(a)==type(b)==int and 0<=i<len(R) and a>0 and b>0 for i,a,b in terms)
    H=m.row(*[(Fraction(a,b),dict(R[i]))for i,a,b in terms])
    assert H=={i:v for i,v in enumerate(f) if v}
def cyclic():
    A,V=read('finalcone')
    V=set(map(tuple,V))
    assert len(A)==len(set(map(tuple,A)))==169 and len(V)==157
    Z=examples()
    assert V<=Z and Z-V=={(4,8,8,8,10,11,11,12,12,12,12,12,12)}
    assert sum(x[5]==x[6] for x in V)==71
    assert all(tuple(norm(f))==tuple(f) for f in A)
    assert all(dot(f,x)>=0 for f in A for x in V)
    assert rank(A)==rank(V)==13
    assert all(rank(x for x in V if not dot(f,x))==12 for f in A)
    assert all(rank(f for f in A if not dot(f,x))==12 for x in V)
    assert set(DD(A,13))==V
    print('Integer double description and all tight spans checked.')
    c=ordered('C')
    assert tuple(c.names[:c.n])==K
    eligible=set()
    counts=0
    for j,t in read('combo'):
        if t is None:continue
        prove(c,t,A[j]);counts+=1
        eligible.update(cuts(A[j]))
    missing=set(map(tuple,A))-eligible
    assert counts==57 and len(missing)==4
    g=(-1,0,1,-1,2,2,0,-1,-2,0,0,0,0)
    prove(m.swap(m.Cone('C')),read('proof170'),g)
    # Submodularity at ABC and ACF, with union ABCF and intersection AC.
    b=(0,0,-1,0,1,1,0,0,-1,0,0,0,0)
    h=[expand([int(t==s)for t in K])for s in K]
    assert tuple(x[7]+x[37]-x[39]-x[5]for x in h)==b
    psi=tuple(x+y for x,y in zip(b,g))
    assert psi==(-1,0,0,-1,3,3,0,-1,-3,0,0,0,0)
    correction=(-1,0,3,-1,0,0,0,-1,0,0,0,0,0)
    strengthened=tuple(x+y for x,y in zip(psi,correction))
    assert missing==set(cuts(strengthened))
    print('165 ordered consequences and four parity-quotient facets checked.')
    print('Cyclic section: dimension 13, 169 facets, 157 rays.')
    return strengthened
def val(f,z):return sum(v*z[j] for j,v in f.items())
def maps(c,z,rec):
    # Every unordered pair of disjoint blocks, up to rotation.
    pairs=sorted({min(tuple(sorted((g[u],g[v])))for g in rot)for u in range(1,64)for v in m.sub(E^u)})
    assert len(pairs)==54
    for j in range(len(c.names)):
        assert type(z[j])==int
    for a,b in pairs:
        L=(a,b)
        bits=[1<<i for i in range(6)if (a|b)>>i&1==0]
        if len(bits)<3:continue
        P=[sum(u for j,u in enumerate(bits) if i>>j&1)for i in range(1<<len(bits))]
        rows=[(s,n)for x,y,s,n in rec if (x,y)==L]
        ii=[(i,j) for i in range(len(P))for j in range(len(P))if i&j==i]
        for s,n in rows:
            assert 0<s<1<<len(P) and n>0 and type(n)==type(s)==int
            # Order-convex support makes the identity / zero maps commute.
            for i,j in ii:
                if s>>i&1 and s>>j&1:
                    assert all(s>>k&1 for k in range(len(P)) if k&i==i and k&j==k)
        for i,j in ii:
            assert val(rho(c,L,P[i],P[j]),z)==sum(n for s,n in rows if s>>i&1 and s>>j&1)
def maprank(c,T,L,U,i):
    b=c.build(T,L,True)
    if not U:return b[i]
    X=c.build(T,L+(U,),True)
    Z=c.build(T|U,L,True)
    prev={}
    for j in range(i+1):
        r=m.row((1,b[j]),(-1,X[j]),(1,prev))
        prev=m.row((1,Z[j]),(-1,r))
    return r
def small(c,z):
    # Verify nonnegativity, monotonicity and chain inequalities even after sharing the lift.
    num=0
    for T,L in list(c.seen):
        if len(L)<2:continue
        B=E^sum(L)^T
        for i in range(len(L)-1):
            def R(a,b):return val(maprank(c,T|a,L,b^a,i),z)
            for d in [0]+list(m.sub(B)):
                assert R(0,d)>=0
                for u in [0]+list(m.sub(d)):
                    assert R(0,d)<=min(R(0,u),R(u,d))
                    for v in [0]+list(m.sub(u)):
                        assert R(v,u)+R(0,d)>=R(0,u)+R(v,d)
                        num+=1
    return num
def perm(f):
    for p in permutations(range(6)):
        yield tuple(f[sum(1<<p[j]for j in range(6)if t>>j&1)-1]for t in range(1,64))
def stock():
    V=set()
    for M,cap,fl in read('stock'):
        if fl:continue
        d=max(a.bit_length()for v in M for a in v)
        B=[[[x>>j&1 for j in range(d)]for x in v]for v in M]
        h=[rankmod((w for j,v in enumerate(B)if s>>j&1 for w in v),2)for s in range(64)]
        if cap==h[-1]:V.update(perm(h[1:]))
    for _,d,A in read('D-matrices'):
        h=realize(101,d,A)
        V.update(perm(h[1:]))
    assert rank(V)==63
    return V
def branches(s):
    (f,terms),examples=read('branches')
    d=dual_form(f)
    V=stock()
    assert len(set(perm(f))|set(perm(d)))==1440
    for g in (f,d):
        assert min(dot(g,h)for h in V)==0
        assert rank(h for h in V if dot(g,h)==0)==62
    print('Two disjoint orbits of 720. Both tight spans have dimension 62.')
    c=T1()
    assert len(c.rows)==20987 and c.n==13 and len(c.names)==278
    assert [z[0]//a for a,z,r in examples]==[14,12,18,20]
    for a,z,r in examples:
        assert a in (1,2) and len(z)==278 and all(sum(z[j]*v for j,v in t)>=0 for t in c.rows)
        y=expand(z[:13])
        assert dual(dual(y))==y
        assert dot(y[1:],f)==dot(dual(y)[1:],d)==dot(s,z[:13])==-a
        maps(c,z,r)
        n=small(c,z)
        zz=[val(q,z) for q in m.rev(c)]
        assert [val(q,zz) for q in m.rev(c)]==z
        assert all(sum(zz[j]*v for j,v in t)>=0 for t in c.rows)
        assert expand(zz[:13])==dual(y)
        if z[0]==12*a:
            assert tuple(dot(t,z[:13]) for t in cuts(s))==tuple(a*v for v in (-1,16,5,10))
            assert tuple(dot(t,zz[:13]) for t in cuts(s))==tuple(a*v for v in (16,-1,10,5))
        small(c,zz)
        print('Witness',z[0]//a,'scale',a,'interval terms',len(r),'chain comparisons',n)
    full=special(ordered('I'),True)
    prove(full,terms,[f[j-1]for j in full.names[:63]])
    assert len(terms)==12 and all(a==b==1 for i,a,b in terms)
    tags=[list(full.rows.values())[j]for j,a,b in terms]
    assert tags[-1]==('second',16,32,4,1,8,2)
    assert sum('second' in str(t)or 'direct' in str(t)for t in tags)==1
    assert tuple(dot(f,expand([int(s==t)for s in K])[1:])for t in K)==(-4,1,6,-3,4,4,-1,-3,-4,0,0,0,0)
    print('The 12-row identity cancels every auxiliary coefficient.')
if __name__=='__main__':
    s=cyclic()
    branches(s)
    print('All checks passed.')
