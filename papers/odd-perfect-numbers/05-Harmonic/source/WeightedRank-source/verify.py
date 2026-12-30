"""Exact finite checks for WeightedRank.md. Run with python3 -B verify.py."""
from fractions import Fraction as F
from itertools import product
from random import Random


def check(x):
    if not x:
        raise AssertionError("check failed")


def rank(A):
    a = [list(map(F,row)) for row in A]
    p = 0
    for j in range(len(a[0])):
        for i in range(p,len(a)):
            if a[i][j] != 0:
                break
        else:
            continue
        a[i],a[p] = a[p],a[i]
        for k in range(p+1,len(a)):
            t = a[k][j]/a[p][j]
            if t:
                a[k] = [x-t*y for x,y in zip(a[k],a[p])]
        p += 1
    return p


def matrix_check(A):
    R = list(map(sum,A))
    C = list(map(sum,zip(*A)))
    S = sum(R)
    cells = [(i,j,v) for i,row in enumerate(A) for j,v in enumerate(row) if v]
    r = rank(A)
    value = sum(F(v*v,R[i]*C[j]) for i,j,v in cells)
    check(value <= r)
    steps = dropped = 0
    for e in range(max(R).bit_length()):
        M = 1 << e
        box = [(i,j,v) for i,j,v in cells if M<=v<2*M]
        if not box:
            continue
        mass = sum(v for i,j,v in box)
        alpha = max(sum(i==u for i,j,v in box) for u in range(len(R)))
        beta = max(sum(j==u for i,j,v in box) for u in range(len(C)))
        kept = [(i,j,v) for i,j,v in box
                if R[i]*mass<=8*alpha*M*S and C[j]*mass<=8*beta*M*S]
        check(2*sum(v for i,j,v in kept)>=mass)
        check(mass**3 <= 2*S**2*r*M*alpha*beta)
        dropped += len(box)-len(kept)
        steps += 1
    return steps, dropped, int(value==r)


def samples():
    for entries in product(range(3),repeat=9):
        yield [entries[i:i+3] for i in range(0,9,3)]
    rng = Random(73013)
    for _ in range(100):
        m,n,b = rng.randrange(3,12),rng.randrange(3,12),rng.randrange(1,4)
        A = [[rng.randrange(6) for _ in range(b)] for i in range(m)]
        B = [[rng.randrange(6) for _ in range(n)] for i in range(b)]
        yield [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
    # Force actual pruning on diagonal boxes with one large off-box entry.
    for n in (25,35,50):
        A = [[int(i==j) for j in range(n)] for i in range(n)]
        A[0][1] = n
        yield A


def exponent_check():
    eta, nu = F(1,400), F(1,490)
    eps, theta = F(1,100000), F(1,500)
    # The three energy exponents are affine in v = log_Q d.
    # Check both ends of the order interval.
    savings = []
    for v in (F(1,2)-eta,F(1,2)+eta):
        for bound in (49*v/20,(104*v-3)/40,(68*v-5)/24):
            savings.append(5*v-2*bound)
        check(1-v-4*nu>0)
        # Lower fourth moment after averaging over the common pair.
        z = 1-v
        lower = 8*(-z-2*nu)+3*z-1-8*nu
        check(lower == 5*v-6-24*nu)
    gap = min(savings)-24*nu
    check(min(savings)==F(99,2000) and gap>0)
    check((1+F(13,20))/2<F(9,10)<1-theta)
    check(F(1,2)-(F(1,2)+eta)*(1-eps)<-eta/2)
    check(F(1,2)+eps<1-theta)
    check(2*eta>nu and nu-2*eps>theta)
    print("Exact exponent checks passed, energy margin", gap)


if __name__ == "__main__":
    count = steps = dropped = equal = 0
    for matrix in samples():
        s,d,e = matrix_check(matrix)
        count += 1
        steps += s
        dropped += d
        equal += e
    check(dropped>0 and equal>0)
    print("Matrices, boxes, dropped cells, sharp matrices:", count,steps,dropped,equal)
    exponent_check()
