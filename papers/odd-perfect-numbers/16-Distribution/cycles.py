"""Exact finite examples for directed returns. Run with Python 3.9+."""
from math import prod, isqrt, gcd
from collections import Counter
from fractions import Fraction as F

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def geom(p,n):
    return (p**n-1)//(p-1)

def audit():
    # Verify the prime identities and every cofactor before restricting.
    rows={
        13:(1,[2,7]),
        7:(6,[29,4733]),
        29:(2,[13,67]),
        67:(16,[239,443,647,11070911,220718351121029]),
        443:(2,[7,28099]),
        4733:(6,[7,70001,69655517,329422297])
    }
    labels=set(q for _,f in rows.values() for q in f)
    assert all(prime(q) for q in labels) and set(rows)<=labels
    assert all(prod(f)==geom(p,a+1) for p,(a,f) in rows.items())
    caps={p:a for p,(a,_) in rows.items()}
    # Compare the walk with deficits added to the diagonal against its stationary
    # equations by solving pi(P-I)=0 over Q.
    for size in (3,5,6):
        s=list(rows)[:size]
        hits=Counter(q for p in s for q in rows[p][1])
        assert all(0<hits[p]<=caps[p] for p in s)
        total=prod(F(prod(rows[p][1]),p**caps[p]) for p in s)
        assert hits[2]==1 and hits[13]==1 and 1<total<2
        for p in s:
            reachable={p}
            for _ in s:
                reachable|={q for j in reachable for q in rows[j][1] if q in s}
            assert reachable==set(s)
        P=[[F(rows[j][1].count(i)+(i==j)*(caps[i]-hits[i]),caps[i]) for j in s] for i in s]
        assert all(sum(row)==1 for row in P)
        A=[[P[i][j]-(i==j) for i in range(size)]+[F(0)] for j in range(size-1)]
        A.append([F(1)]*(size+1))
        for j in range(size):
            r=next(k for k in range(j,size) if A[k][j])
            A[j],A[r]=A[r],A[j]
            A[j]=[x/A[j][j] for x in A[j]]
            for k in range(size):
                if k!=j:
                    A[k]=[x-A[k][j]*y for x,y in zip(A[k],A[j])]
        pi=[z[-1] for z in A]
        assert min(pi)>0 and sum(pi)==1
        assert all(sum(pi[i]*P[i][j] for i in range(size))==pi[j] for j in range(size))
        print("Directed prefix, missing copies, Euler probability with self-loops",
              size,sum(caps[p]-hits[p] for p in s),pi[0])

def small_orders():
    cases=0
    for t in range(7,2000,4):
        if not prime(t):
            continue
        for v in (7,11,13,19,29,31,43,67,101):
            if t<=v or (t+1)%v:
                continue
            n=(t-1)//2
            assert n%2 and geom(v,n)%t==0
            cases+=1
    # Ordinary target 13, required fresh v=7. Small lifts through the CRT.
    tested=0
    for t in range(3,200000,4):
        if t%7!=6 or pow(t,3,13)!=1 or t%13==1 or pow(t,3,169)==1 or not prime(t):
            continue
        assert geom(t,3)%13==0 and geom(t,3)%169!=0 and geom(t,3)%7!=0
        assert pow(7,(t-1)//2,t)==1 and gcd((t-1)//2,2*7*13)==1
        tested+=1
    assert cases and tested
    print("Quadratic reciprocity checks and prescribed lifts",cases,tested)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    audit()
    small_orders()

