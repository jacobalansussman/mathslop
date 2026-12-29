"""Reproduce the finite calculations with Python 3.10+ and no packages."""
from itertools import product
from math import isqrt, prod
from collections import Counter
import sys
if not __debug__:
    sys.exit("Run without -O so assertions are active.")


def children(t):
    a, u, b = t
    c = 3*a + 3*u + b
    d = 4*a + 6*u + 3*b
    e = 3*a + 6*u + 4*b
    f = a + 3*u + 3*b
    points = a, c, d, e, f, b
    v = 2*a + u
    for x, y in zip(points, points[1:]):
        yield x, v, y
        v = 2*y - v


def inverses(t):
    a, u, b = t
    i = 3*a+b-3*u
    j = 4*a+3*b-6*u
    k = 3*a+4*b-6*u
    l = a+3*b-3*u
    return ((a, u-2*a, i), (i, 5*u-4*a-2*b, j),
            (j, 7*u-4*a-4*b, k), (k, 5*u-2*a-4*b, l), (l, u-2*b, b))


def valid(t):
    a, u, b = t
    return min(t)>0 and 4*a*b == 3*u*u+1 and u%2==1 and a%6==b%6==1


def safe(t):
    return all(x%7 for x, _, _ in list(children(t))[1:])


def residue_test():
    # The entire finite part of the crossing proof, including zero endpoints.
    states = [(a,u,b) for a,u,b in product(range(7), repeat=3)
              if (4*a*b-3*u*u-1)%7 == 0]
    one = [t for t in states if safe(t)]
    two = [t for t in one if safe(list(children(t))[2])]
    assert len(one) == 12 and not two
    print("States mod 7, clear first subdivision, clear middle as well:",
          len(states), len(one), len(two))
    print("First subdivision survivors:", one)


def inverse_test():
    level = [(1,1,1)]
    assert not any(t[1]>0 for t in inverses(level[0]))
    total = 0
    for depth in range(1,9):
        nxt = []
        for t in level:
            cc = list(children(t))
            assert [s[::-1] for s in cc[::-1]] == list(children(t[::-1]))
            for i,s in enumerate(cc):
                assert valid(s) and s[1]%4 == (3 if depth%2 else 1)
                assert [(j,v) for j,v in enumerate(inverses(s)) if v[1]>0] == [(i,t)]
                assert s[1] > t[1]
                nxt.append(s)
        total += len(nxt)
        level = nxt
    print("Inverted ordered children through depth 8:", total)


def primes(n):
    sieve = bytearray(b'\x01')*(n+1)
    sieve[0:2]=b'\0\0'
    for i in range(2,isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if sieve[i]]


def K(x):
    assert x%3==1
    return (x*x+x+1)//3


def factors(x, small):
    a=[]
    for p in small:
        if p*p>x: break
        while x%p==0:
            a.append(p)
            x//=p
    if x>1:
        a.append(x)
    return a


def direct_test():
    # Independent sieve. Test all odd x=1 mod 3, including composites,
    # to give the forest claim more opportunities to fail.
    N=1_000_000
    P=primes(N)
    F=[K(6*i+1) for i in range((N-1)//6+1)]
    fs=[[] for _ in F]
    for q in P:
        if q%3!=1: continue
        # A nontrivial cube root and its conjugate give the roots of x²+x+1.
        a=2
        while (u:=pow(a,(q-1)//3,q))==1:
            a+=1
        assert (u*u+u+1)%q==0
        for z in (u,q-1-u):
            for i in range((z-1)*pow(6,-1,q)%q,len(F),q):
                assert F[i]%q==0
                while F[i]%q==0:
                    fs[i].append(q)
                    F[i]//=q
    # Every residual >1 is prime since K(x)<N² and all factors <=N were removed.
    for i,v in enumerate(F):
        if v>1:
            assert v>N
            fs[i].append(v)
        assert prod(fs[i])==K(6*i+1)
    prime_powers=set()
    for p in P:
        if p%3==1:
            x=p
            while x<=N:
                prime_powers.add(x)
                x=x**3
    for restricted in (False,True):
        parent={}
        def find(x):
            if x not in parent: parent[x]=x
            while parent[x]!=x:
                parent[x]=parent[parent[x]]
                x=parent[x]
            return x
        c=Counter()
        G={}
        loops=[]
        for i,fa in enumerate(fs[1:],1):
            x=6*i+1
            if restricted and x not in prime_powers: continue
            c[min(3,len(fa))]+=1
            if len(fa)>2: continue
            a,b=([1]+fa)[-2:]
            if a==b:
                loops.append((x,a))
                continue
            v,w=find(a),find(b)
            assert v!=w, ("cycle",x,a,b)
            parent[v]=w
            G.setdefault(a,[]).append((x,b))
            G.setdefault(b,[]).append((x,a))
        print("Prime-power labels only" if restricted else "All labels", "through",N,
              "one, two, at least three factors:",*[c[j] for j in (1,2,3)])
        assert loops==[(313,181)]
        print("Loops (label, target):",loops)
        if restricted:
            count=0
            for x,q in G[1]:
                assert K(x)==q
                todo=[(1,q)]
                while todo:
                    prev,t=todo.pop()
                    assert t>=q
                    count+=1
                    todo.extend((t,r) for _,r in G[t] if r!=prev)
            print("Vertices checked on branches from 1:",count)
    assert K(7)==19 and K(49)==19*43
    assert K(313)==181**2 and K(229)==97*181
    for inputs in ((7,37,163),(337,283,1597,16231)):
        assert set(inputs)<=set(P)
        rows=[factors(K(x),P) for x in inputs]
        assert all(v==2 for v in Counter(p for row in rows for p in row).values())
        print("Even incidence example:",list(zip(inputs,rows)))
    assert [K(x) for x in (7,19,127)]==[19,127,5419]
    assert K(5419)==31*313*1009
    assert all(x in P for x in (7,19,127,5419,31,313,1009))
    print("Forced chain from 7 verified.")


if __name__=='__main__':
    residue_test()
    inverse_test()
    direct_test()
    print("Finite checks passed.")
