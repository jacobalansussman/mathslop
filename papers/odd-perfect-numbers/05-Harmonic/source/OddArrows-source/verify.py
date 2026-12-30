"""Exact finite checks for OddArrows.md. Run with python3 -B verify.py."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, gcd, lcm, prod


def check(condition):
    if not condition:
        raise AssertionError("invariant failed")


def geometric(x, n):
    return (x**n-1)//(x-1)


def forms():
    xs = (3,5,7,11,13)
    count = mixed = 0
    for lengths in ((3,3,3,3,3), (3,5,7,9,11), (7,9,3,5,3)):
        values = [Q(x**n-1,x**n) for x,n in zip(xs,lengths)]
        for cs in product(range(-2,3),repeat=len(xs)):
            if not any(cs):
                continue
            lhs = prod((v**c for v,c in zip(values,cs) if c>0), start=Q(1))
            rhs = prod((v**-c for v,c in zip(values,cs) if c<0), start=Q(1))
            check(gcd(lhs.denominator, rhs.denominator)==1 and lhs!=rhs)
            mixed += int(min(cs)<0<max(cs))
            count += 1
    # An actual relation S_2(3) = 13 and S_2(29) = 13*67.
    check(geometric(3,3) == 13 and geometric(29,3) == 13*67)
    check(Q(3**3-1,3**3)/Q(29**3-1,29**3) == Q(2*29**3, 28*67*3**3))
    print("Nonzero forms and mixed signs:", count, mixed)


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def squarefree(f):
    f = list(map(Q,f))
    g = [i*c for i,c in enumerate(f)][1:]
    while g:
        while len(f)>=len(g):
            q = f[-1]/g[-1]
            k = len(f)-len(g)
            for i,c in enumerate(g):
                f[k+i] -= q*c
            trim(f)
        f,g = g,f
    return len(f)==1


def critical_poly(a):
    # w=(a+1)/(a+1-a*v). Clear w^(a-1) in S'_a(v).
    f = [Q(0)]*a
    for j in range(1,a+1):
        scale = j*Q(a+1,a)**(j-1)
        for k in range(j):
            f[a-j+k] += scale*comb(j-1,k)*(-1)**(j-1-k)
    check(f[0] and f[-1] and -f[-2]/f[-1]>0 and squarefree(f))
    return f


def branches():
    seen = set()
    for a in range(2,22,2):
        f = critical_poly(a)
        for m,R in product(range(1,11),range(1,12)):
            # Substitute w=R*y^m, then normalize to monic.
            g = [Q(0)]*((a-1)*m+1)
            for i,c in enumerate(f):
                g[i*m] = c*R**i
            g = tuple(c/g[-1] for c in g)
            check(g not in seen)
            seen.add(g)
    print("Distinct normalized branch polynomials:", len(seen))


def spacing():
    tested = tight = 0
    def verify(A,M,d):
        nonlocal tested, tight
        check(2*d<=A)
        for B in (1, 3, M+2, 10*M+1):
            L = A*B
            check(2*d*(B+M)-(L-1)<=2*d*(M+1))
            tested += 1
            tight += int(2*d==A)
    for a,m in product(range(2,26,2),range(1,24)):
        d1 = a//gcd(a,m)
        if gcd(a,m)>1:
            verify(a,m,d1)
        for b,u in product(range(2,26,2),range(1,24)):
            verify(a*b, m+u, lcm(d1,b//gcd(b,u)))
    print("Spacing tests and borderline 2d=A:", tested, tight)


def paths(n=5):
    # Model a whole injective permutation, remove arbitrary starts,
    # preserve the original incoming weight when marking more stops.
    cases = marked = 0
    for f in permutations(range(n)):
        inv = [f.index(x) for x in range(n)]
        for mask in range(1 << n):
            removed = {x for x in range(n) if mask >> x & 1}
            stops = removed | {f[x] for x in removed}
            for x in range(n):
                if x in stops:
                    continue
                check(inv[x] not in removed)
                # Outgoing weights are distinct integers x+1 here.
                if x <= inv[x]:
                    stops.add(x)
            for x in range(n):
                y, steps = x, 0
                while y not in stops:
                    y = f[y]
                    steps += 1
                    check(steps<=n)
            seen = set(stops)
            for s in stops:
                y = inv[s]
                while y not in stops:
                    check(y not in seen)
                    seen.add(y)
                    y = inv[y]
            check(len(seen)==n)
            cases += 1
            marked += int(len(stops)<n)
    print("Graph masks and masks retaining an unmarked start:", cases, marked)


if __name__ == "__main__":
    forms()
    branches()
    spacing()
    paths()
