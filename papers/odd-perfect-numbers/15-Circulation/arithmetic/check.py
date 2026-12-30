"""Recheck the constants and directed inequalities using exact rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt, prod
from random import Random


def need(ok):
    if not ok:
        raise ArithmeticError("density certificate failed")


def bounded_log(n):
    # log(z)=2 atanh((z-1)/(z+1)). Reduce the argument to [1,2].
    def pair(z):
        t = (z-1)/(z+1)
        v = sum(2*t**i / i for i in range(1, 32, 2))
        return v, v+2*t**33/(33*(1-t*t))

    m = n.bit_length()-1
    v, w = pair(Q(n, 2**m))
    a, b = pair(Q(2))
    return (v+m*a, w+m*b)


def constants():
    B = bounded_log(2)[1]
    C = Q(16, 3)*bounded_log(10)[1]
    # At m=165, m/6-C > sqrt(2B*m), beyond the positive root.
    need(Q(165,6)-C > 0 and (Q(165,6)-C)**2 > 330*B)
    primes = [p for p in range(3, 98, 2)
              if all(p % j for j in range(3, isqrt(p)+1,2))]
    lo = [bounded_log(p)[0] for p in primes]
    need(len(lo) == 24 and 2*sum(lo) > 165)
    need(3*prod(1+B/u for u in lo[:-1]) < 327)
    print("Certified conditional bounds H_* < 165, count <= 23, R < 327")


def solve(M, h):
    # Set r_0=1 and solve the other n-1 stationary equations.
    n = len(h)
    A = [[Q((h[j] if i == j else 0) - M[i][j]) for i in range(1,n)]
         + [Q(M[0][j])] for j in range(1,n)]
    for i, row in enumerate(A):
        pivot = row[i]
        need(pivot > 0)
        A[i] = [v / pivot for v in row]
        for j, z in enumerate(A):
            if j != i:
                A[j] = [a-z[i]*b for a,b in zip(z,A[i])]
    return [Q(1)] + [row[-1] for row in A]


def network(n, extra, rng):
    # A chain with a prescribed column surplus at each ordinary vertex.
    # Additional directed cycles preserve the surplus and can break reversibility.
    M = [[0]*n for _ in range(n)]
    b = [rng.randrange(1, 4) for _ in range(n)]
    B = sum(b)
    for i in range(n-1):
        c = B + rng.randrange(1, n+1)
        M[i+1][i] = c
        M[i][i+1] = c + sum(b[i+1:])
    for _ in range(extra):
        perm = rng.sample(range(n), rng.randint(3,n))
        for i,j in zip(perm, perm[1:]+perm[:1]):
            M[i][j] += B+1
    h = [sum(row) for row in M]
    r = solve(M,h)
    edges = [(i,j,M[i][j]) for i in range(n) for j in range(n) if M[i][j]]
    need(min(r[1:])>1)
    for j in range(n):
        need(sum(row[j] for row in M) == h[j]+b[j]-B*(j==0))
        need(sum(row[j]*z for row,z in zip(M,r)) == h[j]*r[j])
    for i,j,w in edges:
        need(w*(r[i]-r[j]) <= B*r[j])
    for t in sorted(set(r[1:])):
        U = {i for i in range(n) if r[i] > t}
        lhs = sum(w*(r[i]-t) for i,j,w in edges if i in U and j not in U)
        lhs += sum(w*(t-r[i]) for i,j,w in edges if j in U and i not in U)
        need(lhs == t*sum(b[i] for i in U))

    tests = 0
    strips = 0
    for t in (Q(3), (1+max(r))/2, max(r)):
        if t > max(r):
            continue
        x = [(min(z,t)-1)/(t-1) for z in r]
        beta = B*(t+1)/(t-1)
        d = sum(w*(x[i]-x[j])**2 for i,j,w in edges)
        v = sum(z*z*u for z,u in zip(x,b))
        m = sum(z*z*u for z,u in zip(x,h))
        J = sum(w*max(x[i]**2-x[j]**2,0) for i,j,w in edges)
        need(d <= beta and (2*J+v)**2 <= d*(4*m+2*v-d) and J**2 <= beta*m)
        high = sum(u for u,z in zip(h,x) if z == 1)
        levels = sorted(set(x))
        cuts = []
        groups = {}
        for l,u in zip(levels, levels[1:]):
            H = sum(w for w,z in zip(h,x) if z > l)
            L = sum(w for i,j,w in edges if x[i] > l >= x[j])
            cuts.append((H,L))
            a = high
            while 2*a <= H:
                a *= 2
            if a not in groups:
                groups[a] = [l,u]
            groups[a][1] = u
        need(any(L*L*high <= beta*H*H for H,L in cuts))
        total = 0
        bound = 0
        for a,(l,u) in groups.items():
            F = min(L for H,L in cuts if H >= a)
            y = [max(0,min(z,u)-l) for z in x]
            energy = sum(w*(y[i]-y[j])**2 for i,j,w in edges)
            need(((u-l)*F)**2 <= 2*a*energy)
            total += energy
            bound += Q(2*a,F*F)
            strips += 1
        need(total <= d and beta*bound >= 1)
        tests += 1
    return tests, strips


def ladder(n):
    M = [[0]*(n+1) for _ in range(n+1)]
    b = [Q(1,2*n)]*n+[Q(1,2)]
    for i in range(1,n+1):
        d = n+1-i
        M[i][i-1] = 2*d*d.bit_length()
        M[i-1][i] = M[i][i-1]+sum(b[i:])
    h = list(map(sum,M))
    r = solve(M,h)
    need(r[-1] >= prod(1+Q(1,4*d*d.bit_length()) for d in range(1,n+1)))
    for i in range(n+1):
        need(sum(row[i] for row in M) == h[i]+b[i]-(i==0))
    for mask in range(1,2**n):
        U = {i for i in range(1,n+1) if mask & (1<<(i-1))}
        H = sum(h[i] for i in U)
        L = sum(M[i][j] for i in U for j in range(n+1) if j not in U)
        d = n+1-min(U)
        need(H <= 5*d*d*d.bit_length() and L >= 2*d*d.bit_length())
    return 2**n-1


def main():
    constants()
    print("Ladder cuts",sum(ladder(n) for n in range(1,12)))
    rng = Random(2481)
    cases = [network(n, extra, rng) for n in range(3,17) for extra in (0,1,3)]
    print("Synthetic directed flows, truncations and mass strips",
          len(cases), sum(c[0] for c in cases), sum(c[1] for c in cases))


if __name__ == "__main__":
    main()
