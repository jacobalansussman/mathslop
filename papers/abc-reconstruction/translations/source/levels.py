"""Exact flag, transition and boundary checks over prime fields. No imports outside Python."""
from random import Random
from math import floor
import json

def mat(n, f):
    return [[f(i,j)%p for j in range(n)] for i in range(n)]


def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]


def add(A,B,c=1):
    return [[(x+c*y)%p for x,y in zip(a,b)] for a,b in zip(A,B)]


def rank(M):
    a = [row[:] for row in M]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[r] = a[r],a[i]
        u = pow(a[r][j],-1,p)
        for i in range(r+1,len(a)):
            c = u*a[i][j]
            a[i] = [(x-c*y)%p for x,y in zip(a[i],a[r])]
        r += 1
    return r


def levels(weights, F, u, R):
    n = len(F)
    I = mat(n,lambda i,j:i==j)
    # Invert a lower triangular unipotent frame by a finite geometric sum.
    M = add(I,F,-1)
    G = I
    for _ in range(n-1):
        G = add(I,mul(M,G))
    assert mul(G,F) == I
    w = [max(0,min(R,t-u+1)) for t in weights]
    return [mul(mul(F,mat(n,lambda i,j:i==j and w[i]==k)),G) for k in range(R+1)]


def transition(B,A,s):
    out = mat(len(B[0]),lambda i,j:0)
    for i,y in enumerate(B):
        for j,x in enumerate(A):
            block = mul(y,x)
            if i < j:
                assert not any(map(any,block))
            else:
                out = add(out,block,pow(s,i-j,p))
    return out


def flag_trials(rng,count):
    n,R = 6,4
    I = mat(n,lambda i,j:i==j)
    stats = dict(corners=0,nonzero=0,products=0,strict_tail_bounds=0,distinct_pairs=0)
    for _ in range(count):
        w = sorted(rng.randrange(-2,6) for _ in range(n))
        frames = [mat(n,lambda i,j:int(i==j) if i<=j else rng.randrange(p))
                  for _ in range(4)]
        total = 0
        distinct = False
        for u in range(6,-4,-1):
            A,B,C,D = [levels(w,F,u,R) for F in frames]
            E = add(I,B[0],-1)
            Q = add(E,B[1],-1)
            M = mul(B[1],A[0])
            r = rank(mul(E,A[0]))
            b = rank(M)
            total += b
            assert r <= total
            distinct |= bool(r)
            stats["strict_tail_bounds"] += int(r<total)
            stats["nonzero"] += int(b>0)
            stats["corners"] += 1
            for s in range(p):
                X = transition(B,A,s)
                assert mul(transition(C,B,s),X)==transition(C,A,s)
                assert mul(transition(A,B,s),X)==I
                assert mul(mul(B[1],X),A[0])==add(mat(n,lambda i,j:0),M,s)
                t,v = rng.randrange(p),rng.randrange(p)
                prod = mul(transition(D,C,v),mul(transition(C,B,t),X))
                # First order block, lifted along the final frame to the carrier.
                actual = mul(D[1],add(prod,I,-1))
                prediction = mat(n,lambda i,j:0)
                for a,b_,z in [(A,B,s),(B,C,t),(C,D,v)]:
                    prediction = add(prediction,mul(D[1],mul(b_[1],a[0])),z-1)
                assert actual==prediction
                assert mul(add(I,E,-1),add(prod,I,-1))==mat(n,lambda i,j:0)
                assert mul(add(I,Q,-1),mul(add(prod,I,-1),E))==mat(n,lambda i,j:0)
                stats["products"] += 1
        assert distinct == bool(total)
        stats["distinct_pairs"] += int(distinct)
    return stats


def examples():
    I = [[1,0],[0,1]]
    frame = lambda c:[[1,0],[c%p,1]]
    # A p-step chain at s=0. Changing the centre crosses a carry.
    A = [levels([0,1],frame(z//p),1,2) for z in range(p+1)]
    path, power = I,I
    for i in range(p):
        path = mul(path,transition(A[i],A[i+1],0))
        power = mul(power,transition(A[0],A[1],0))
    assert path == transition(A[0],A[-1],0) != power == I
    # A gap p becomes 1 at the boundary. Check exponents, not function values.
    R = p+2
    samples = []
    for c in range(-R,p+2):
        B,A = [levels([0,p],frame(t),c+1,R) for t in (1,0)]
        gaps = [i-j for i in range(R+1) for j in range(i)
                if rank(mul(B[i],A[j]))]
        if c<=0 and p<c+R:
            assert gaps==[p]
        if c==p-1:
            assert gaps==[1]
        samples.append([c,gaps])
    return dict(path_entry=path[1][0],power_entry=power[1][0],full_gaps=samples)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(23122026)
    results = {}
    for p in (2,3,5,7):
        results[p] = dict(flags=flag_trials(rng,12),examples=examples())
    print(json.dumps(results,indent=2))
