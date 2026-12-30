"""Exact finite controls for excursion, resistance and reversal identities."""
from fractions import Fraction as F
from itertools import combinations


def require(condition):
    if not condition:
        raise ArithmeticError("failed exact flow check")


def solve(a, b):
    w = [list(map(F, row)) + [F(t)] for row, t in zip(a, b)]
    for i in range(len(w)):
        j = next(j for j in range(i, len(w)) if w[j][i])
        w[j], w[i] = w[i], w[j]
        w[i] = [x / w[i][i] for x in w[i]]
        for j in range(len(w)):
            if j != i:
                w[j] = [x - w[j][i] * y for x, y in zip(w[j], w[i])]
    return [r[-1] for r in w]


def network(size, seed):
    # Row/column drift is -1 at 0 and positive everywhere else.
    m = [[F(0) for j in range(size)] for i in range(size)]
    for i in range(size-1):
        for j in range(i+1, size):
            if j == i + 1 or (seed * (i+j) + i*j) % 5 == 3:
                s = 2 + (11*i + 9*j + seed) % 4
                m[i][j] = m[j][i] = F(s)
        m[i][i+1] += 1-F(i, 2*size)
    if seed % 2:
        for i in range(size):
            j = (i+1) % size
            m[i][j] += 2
    return m


def potential(m, a, c):
    s = range(len(m))
    equations = [([int(i == j) for j in s] if i in a or i in c else
                  [sum(m[i])*int(i == j)-m[i][j] for j in s]) for i in s]
    return solve(equations, [int(i in a) for i in s])


def log_upper(x):
    # x >= 1. Bound the tail of log(x)=2*atanh(t) geometrically.
    t = (x-1)/(x+1)
    return 2*t + 2*t**3/3 + 2*t**5/(5*(1-t**2))


def test(m):
    s = range(len(m))
    h = [sum(r) for r in m]
    delta = [sum(row[i] for row in m)-h[i] for i in s]
    require(delta[0] == -1 and min(delta[1:]) > 0)
    a = [[h[i]*int(i == j)-m[j][i] for j in s] for i in s]
    a[0] = h
    r = solve(a, [1]+[0]*(len(m)-1))
    require(min(r[1:]) > r[0] > 0 and r[0]*sum(h) <= 1)
    w = [[m[i][j]+m[j][i] for j in s] for i in s]
    for j in s:
        rev = [m[i][j]*r[i]/(r[j]*h[j]) for i in s]
        out = [m[i][j]/(h[j]+delta[j]) for i in s]
        require(sum(rev) == sum(out) == 1)
        require(sum(abs(u-v) for u, v in zip(rev, out)) <= 2/h[j])
        for i in s:
            require(m[i][j]*abs(r[i]/r[j]-1) <= 1)
    cases = barriers = 0
    for k in range(1,len(m)):
        for members in combinations(s[1:], k):
            A = set(members)
            q = potential(m, A, {0})
            p = {i:1-sum(m[i][j]*q[j] for j in s)/h[i] for i in A}
            left = sum((r[i]-r[0])*h[i]*p[i] for i in A)
            right = r[0]*sum(delta[j]*q[j] for j in s)
            require(0 < left == right <= 1/sum(h))
            cases += 1
            lo = min(r[i] for i in A)
            C = {j for j in s if r[j] < lo}
            x = potential(w, A, C)
            energy = sum(m[i][j]*(x[i]-x[j])**2 for i in s for j in s)
            # B=1, every positive M>=2. The clipped proof uses
            # kappa=(log(2)-1/2)/log(2)^2 and 1/kappa > 7/3.
            require(energy > 0 and log_upper(lo/max(r[j] for j in C))*energy <= F(7,3))
            barriers += 1
    return cases, barriers


def chain(n):
    k = n**3
    s = [n+F(k,t*(t+1)) for t in range(k,0,-1)]
    u = [1-F(i,2*k) for i in range(k)]
    h = [F(0)]*(k+1)
    r = [F(1)]*(k+1)
    for i in range(k):
        h[i] += s[i]+u[i]
        h[i+1] += s[i]
        r[i+1] = r[i]*(1+u[i]/s[i])
        require(r[i+1]*s[i] == r[i]*(s[i]+u[i]))
    mass = [x*y/r[-2] for x,y in zip(h,r)]
    require(min(h) >= n and sum(r) <= (5*n+1)*r[-1])
    if n <= 5:
        for a in range(1,k+1):
            for i in range(k-a+2):
                outward = (s[i-1] if i else 0)
                if i+a<=k:outward += s[i+a-1]+u[i+a-1]
                require(sum(h[i:i+a]) <= (2*a*a-1)*outward + a-1)
    return sum(mass[-2:])/sum(mass), sum(h[-2:])/sum(h)


if __name__ == "__main__":
    results = [test(network(size, seed)) for size in range(3,8) for seed in range(6)]
    print("Rational networks, excursion identities, resistance controls",
          len(results), *map(sum, zip(*results)))
    points = [chain(n) for n in (3,5,8,10)]
    require(points[-1][0] > points[0][0] and points[-1][1] < points[0][1])
    print("Two endpoint masses, stationary and row weights, per mille rounded down",
          [(int(1000*a), int(1000*b)) for a,b in points])
