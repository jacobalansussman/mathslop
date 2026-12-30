"""Exact checks for TailCount.md. Run with python3 -B verify.py."""
from fractions import Fraction
from itertools import product
from math import gcd


def check(condition):
    if not condition:
        raise AssertionError("invariant failed")


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in pivots:
                pivots[i] = [x/v[i] for x in v]
                break
            v = [a-v[i]*b for a,b in zip(v,pivots[i])]
    return len(pivots)


def grouping():
    n = 6
    count = 0
    for targets in product(range(3), repeat=n):  # 0 = small/absent
        mult = [1+(i*3+targets[i])%5 for i in range(n)]
        leaders, coeff = {}, []
        for p,y in enumerate(targets):
            row = [0]*n
            if not y:
                row[p] = 1
            elif y in leaders:
                z = leaders[y]
                row[p],row[z] = mult[z],-mult[p]
            else:
                leaders[y] = p
                continue
            for t in (1,2):
                check(sum(c*m for c,m,u in zip(row,mult,targets) if u==t)==0)
            coeff.append(row)
        check(rank(coeff)==len(coeff)==n-len(leaders))
        # Map the coefficients to a dependent sample of residual rows.
        B = [[1,i+1,(i+1)**2,2*(i+1)+1] for i in range(n)]
        mat = [[sum(c*v for c,v in zip(row,col)) for col in zip(*B)] for row in coeff]
        check(rank(mat)<=rank(B))
        count += 1
    print("Target partitions with labels:", count)


def splits():
    count = 0
    for n in range(3, 32):
        for q in (3,5,7,11,13,17,19,23,29,31,37,41,43):
            if n%q == 0:
                continue
            roots = [x for x in range(q) if pow(x,n,q)==1]
            check(len(roots)==gcd(n,q-1))
            lifts = [x for x in range(q*q) if pow(x,n,q*q)==1]
            check(sorted(x%q for x in lifts)==roots)
            for x in roots:
                f = sum(pow(x,i,q) for i in range(n))
                check((f%q==0)==(x!=1))
            count += 1
    print("Root and unique-lift tests:", count)


def intervals():
    count = 0
    for a in range(2,1001):
        check(2*(10*a+1)**a < 3*(10*a)**a)
    for F in range(1,1001):
        D = 1000*F
        L = (D+1)*(D+2)//2
        check(L-1 > 16*(D*(F+1)+1+2*L.bit_length()))
        count += 1
    print("Exact determinant margin tests:", count)


def path_counts(n):
    count = tight = long = 0
    choices = [[-1]+list(range(x+1,n+2)) for x in range(n)]
    for arrows in product(*choices):
        if any(arrows.count(j)>1 for j in range(n)):
            continue
        if any(arrows.count(j)>2 for j in (n,n+1)):
            continue
        stops = arrows.count(-1)
        external = len({y for y in arrows if y>=n})
        depth = [1]*n
        for x in reversed(range(n)):
            if 0<=arrows[x]<n:
                depth[x] = 1+depth[arrows[x]]
        bound = max(depth)*(stops+2*external)
        check(n<=bound)
        count += 1
        tight += int(bound==n)
        long += int(max(depth)>=4)
    print("Path systems, equality, depth at least four:", count, tight, long)


if __name__ == "__main__":
    grouping()
    splits()
    intervals()
    path_counts(6)
