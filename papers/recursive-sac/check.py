"""Algebra checks for the cycle expansion. Python 3.10+, standard library.

The matrices here are finite formal data. They are not asserted to arise
as arithmetic packets. Nothing in this file builds an arithmetic frame.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product, combinations
from math import prod
from random import Random

rng = Random(387)
I = (1,0,0,1)
Z = (0,0,0,0)


def mul(m,n):
    a,b,c,d = m
    e,f,g,h = n
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def transpose(m):
    a,b,c,d = m
    return (a,c,b,d)


def add(m,n):
    return tuple(x+y for x,y in zip(m,n))


def trace(m):
    return m[0]+m[3]


def rnd():
    return tuple(rng.randint(-2,2) for _ in range(4))


def put(M,i,j,a):
    M[i,j] = a
    M[j,i] = transpose(a)


def model(n):
    weights = [rng.randint(-4,4) for _ in range(n)]
    M = {}
    for i,j in combinations(range(n),2):
        put(M,i,j,rnd())
    return weights,M


def cyclic(M,cycle):
    ret=I
    for i,j in zip(cycle,cycle[1:]+cycle[:1]):
        ret=mul(M[i,j],ret)
    return trace(ret)


def covers(w,M,V):
    # Unoriented vertex recursion with a distinguished least vertex.
    @lru_cache(None)
    def go(vs):
        if not vs:
            return F(1)
        i,*rest=vs
        z=w[i]*go(tuple(rest))
        for j in rest:
            z-=F(sum(a*a for a in M[i,j]),2)*go(tuple(t for t in rest if t!=j))
        for r in range(2,len(vs)):
            for path in permutations(rest,r):
                if path[0]<path[-1]:
                    z-=cyclic(M,(i,)+path)*go(tuple(t for t in rest if t not in path))
        return z
    return go(tuple(V))


def leibniz(w,M,V):
    # Directed permutations. Use right multiplication along each orbit,
    # traversing edges backwards. Real trace is reversal invariant.
    z=F(0)
    for perm in permutations(V):
        succ=dict(zip(V,perm))
        unused=set(V)
        v=F(1)
        while unused:
            i=unused.pop()
            j=succ[i]
            if j==i:
                v*=w[i]
                continue
            b=M[j,i]
            while j!=i:
                unused.remove(j)
                h=succ[j]
                b=mul(b,M[h,j])
                j=h
            v*=-F(trace(b),2)
        z+=v
    return z


def mixed(w,M,V,steps):
    # A None endpoint is a unary pin. Each edge changes both widths.
    result=F(0)
    for bits in product((0,1),repeat=len(steps)):
        u=w.copy()
        N=M.copy()
        for yes,(i,j,m,n,A) in zip(bits,steps):
            if yes:
                u[i]+=m
                if j is not None:
                    u[j]+=n
                    put(N,i,j,add(N[i,j],A))
        result+=(-1)**(len(bits)-sum(bits))*covers(u,N,V)
    return result


def test_models():
    stats=[0]*4
    units=[I,(0,-1,1,0),(1,0,0,-1),(0,1,1,0)]
    wrong_order=0
    for n in range(1,7):
        V=tuple(range(n))
        for trial in range(6):
            w,M=model(n)
            z=covers(w,M,V)
            assert z==leibniz(w,M,V)
            stats[0]+=1
            U=[rng.choice(units) for i in V]
            N={(i,j):mul(mul(U[j],a),transpose(U[i])) for (i,j),a in M.items()}
            assert covers(w,N,V)==z
            for v in V:
                assert mixed(w,M,V,[(v,None,3,0,None)])==3*covers(w,M,[t for t in V if t!=v])
                stats[1]+=1
            if n<3 or trial>=3:
                continue
            for k in range(3,n+1):
                order=rng.sample(V,n)
                W=order[:k]
                O=order[k:]
                outside=covers(w,M,O)
                path=[(i,j,rng.randint(1,3),rng.randint(1,3),rnd()) for i,j in zip(W,W[1:])]
                A=I
                wrong=I
                for *_,a in path:
                    A=mul(a,A)
                    wrong=mul(wrong,a)
                ma=prod(s[2] for s in path)
                na=prod(s[3] for s in path)
                C=rnd()
                s=trace(mul(transpose(C),A))
                wrong_order+=s!=trace(mul(transpose(C),wrong))
                closing=(W[0],W[-1],2,3,C)
                assert mixed(w,M,V,path+[closing])==outside*(3*ma+2*na-s)
                stats[2]+=1
                pin=(W[-1],None,5,0,None)
                assert mixed(w,M,V,path+[pin])==outside*5*ma
                stats[3]+=1
    assert wrong_order>0
    print("cover/permutation and vertex symmetry:",stats[0])
    print("unary deletion:",stats[1])
    print("cycle and marked path differences:",stats[2],stats[3])
    print("instances detecting a reversed open product:",wrong_order)


def test_group():
    # S3 acts on sum-zero vectors in Z^3 with basis e1-e3,e2-e3.
    G=list(permutations(range(3)))
    def compose(g,h):
        return tuple(g[i] for i in h)
    def rho(g):
        h=tuple(g.index(i) for i in range(3))
        return tuple(int(h[j]==i)-int(h[2]==i) for i in [0,1] for j in [0,1])
    def ft(a):
        return tuple(sum(a[g]*rho(g)[k] for g in G) for k in range(4))
    def conv(a,b):
        c=dict.fromkeys(G,0)
        for g,h in product(G,repeat=2):
            c[compose(g,h)]+=a[g]*b[h]
        return c
    def randfun():
        return {g:rng.randint(-3,3) for g in G}
    diff=0
    for _ in range(100):
        a,b=randfun(),randfun()
        c=ft(conv(a,b))
        assert c==mul(ft(b),ft(a))
        diff+=c!=mul(ft(a),ft(b))
    assert diff>0
    print("inverse Fourier order on S3 (counting measure): 100, wrong order detected:",diff)


def test_square():
    # Fourth moment in the square identity, tested on formal real matrices.
    for _ in range(80):
        p=rnd()
        M={}
        for i,j in combinations(range(4),2):
            put(M,i,j,p if i<2<=j else Z)
        a=mul(transpose(p),p)
        assert covers([0]*4,M,range(4))==2*F(trace(a),2)**2-trace(mul(a,a))
    print("square identity (formal data, no arithmetic positivity assumed): 80")


def test_phase():
    # A conjugate pair can be represented by the real rotation block.
    # diag(1,1) has energy one. The trace gives twice the real part.
    for u in [F(n,7) for n in range(-20,21)]:
        x=(1-u*u)/(1+u*u)
        y=2*u/(1+u*u)
        M={}
        put(M,0,1,I)
        put(M,1,2,I)
        put(M,0,2,(x,-y,y,x))
        assert x*x+y*y==1
        assert covers([0]*3,M,range(3))==-2*x
    print("phase identity via rational rotations: 41")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    test_models()
    test_group()
    test_square()
    test_phase()
    print("All algebra checks passed.")
