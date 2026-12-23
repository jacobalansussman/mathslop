"""Finite checks only. Python 3.10+, standard library, assertions enabled."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def primes(n):
    return [x for x in range(2, n + 1)
            if all(x % j for j in range(2, isqrt(x) + 1))]


def phi5(x):
    return 1 + x + x*x + x**3 + x**4


def phi3(x):
    return x*x + x + 1


def star_and_chain():
    pairs = 0
    cases = Counter()
    for x, y in combinations(primes(4000), 2):
        g = gcd(phi5(x), phi5(y))
        if g == 1:
            continue
        # Extract every common prime, including when the gcd is composite.
        d = 2
        factors = []
        while d*d <= g:
            if g % d == 0:
                factors.append(d)
                while g % d == 0:
                    g //= d
            d += 1
        if g > 1:
            factors.append(g)
        for q in factors:
            pairs += 1
            assert q < 3*x*y
            if q <= y or q == 5:
                cases["small"] += 1
            elif (x*y-1) % q == 0:
                cases["inverse"] += 1
            elif (x*x-y) % q == 0:
                cases["square"] += 1
                assert 0 < abs(x*x-y) <= x*y
            else:
                cases["polynomial"] += 1
                assert (y*y-x) % q == 0
                assert (1+x+y+x*y+x*x) % q == 0
                assert 1+x+y+x*y+x*x < 3*x*y
    print("Common fifth-order or length-prime incidences:", pairs, sorted(cases.items()))
    assert phi5(4) % 31 == phi5(2) % 31 == 0 and 31 > 3*2*4
    lengths = []
    for x in range(7):
        y = x
        for i, f in enumerate([phi3, phi5, phi3, phi5, phi3], 1):
            y = f(y) % 7
            if y == 0:
                lengths.append(i)
                break
    assert len(lengths) == 7 and max(lengths) == 5
    print("First zero mod 7, starting residues 0..6:", lengths)


def sieve():
    assert F(19, 10)*F(13, 25) == F(988, 1000) < F(99, 100)
    assert 2*F(13, 25) == F(104, 100) < F(108, 100)
    assert F(99, 100)+F(4, 1000)+1 < 2
    assert F(108, 100)+F(4, 1000) < F(11, 10)
    ps = primes(127)
    tests = 0
    for z in (3, 7, 19, 37, 61):
        ds = [i for i in range(1, z+1) if all(i % (p*p) for p in ps)]
        mu = {i: (-1)**sum(i % p == 0 for p in ps) for i in ds}
        phi = {i: sum(gcd(j,i) == 1 for j in range(1,i+1)) for i in ds}
        G = sum(F(1, phi[r]) for r in ds)
        y = {r: F(mu[r], phi[r])/G for r in ds}
        w = {d: d*sum(mu[r//d]*y[r] for r in ds if r % d == 0) for d in ds}
        assert w[1] == 1 and all(abs(w[d]) <= d for d in ds)
        assert all(sum(w[d]/d for d in ds if d%r == 0) == y[r] for r in ds)
        assert sum(w[d]*w[e]/lcm(d,e) for d in ds for e in ds) == 1/G
    for q in ps:
        if q < 29:
            continue
        for m in ps:
            if (q-1) % m:
                continue
            H = {u for u in range(q) if pow(u, m, q) == 1}
            assert len(H) == m
            for b in (1, 11, 13):
                for d in (1, 2, 3, 5, 6, 10, 15, 30):
                    step = b*d
                    start = next(k for k in range(1, step+1) if k%d == 0 and (k-1)%b == 0)
                    for offset in (0, 1, 5, q+9):
                        assert sum((start+i*step)%q in H for i in range(offset,offset+q)) == m
                        tests += 1
    print("Exact sieve quadratics: 5. Complete progression blocks:", tests)


def solve(matrix):
    """Solve with exact elimination. Rows include the right hand side."""
    n = len(matrix)
    for j in range(n):
        pivot = next(i for i in range(j, n) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        row = matrix[j]
        a = row[j]
        for k in range(j, n+1):
            row[k] /= a
        for i in range(j+1, n):
            a = matrix[i][j]
            if a:
                for k in range(j, n+1):
                    matrix[i][k] -= a*row[k]
    x = [F(0)]*n
    for i in reversed(range(n)):
        x[i] = matrix[i][-1] - sum(x[j]*matrix[i][j] for j in range(i+1,n))
    return x


def sample(m, n, sidon):
    """A small cyclic top graph. Test its universal covering tree directly.
    The arbitrary-K proof instead uses a top graph of large girth.
    """
    assert m % 2 == n % 2 == 0 and m % 5 == 0
    a = lambda i, t: 2*(i % m)+t
    b = lambda i: 2*m+(i % m)
    A = list(range(2*m))
    B = list(range(2*m,3*m))
    size = 3*m
    d = [2]*len(A) + [4]*len(B)
    edges = []
    if sidon:
        # Five disjoint balanced top blocks become connected by the paths.
        # Pair differences across the two shift sets are all distinct.
        r = m//5
        shifts = ((0,1,4,10),(0,2,7,15))
        diff = [(j-i)%r for xx in shifts for i in xx for j in xx if i!=j]
        assert len(set(diff)) == len(diff)
        cut = []
        for k in range(5):
            for i in range(r):
                for t in range(2):
                    for pos, off in enumerate(shifts[t]):
                        u, v = a(k*r+i,t), b(k*r+(i+off)%r)
                        edges.append((u,v) if pos<2 else (v,u))
                        if i==t==0 and pos==(2 if k<2 else 0):
                            cut.append(edges[-1])
    else:
        for i in range(m):
            for t in range(2):
                edges.extend([(a(i,t), b(i)), (a(i,t), b(i+1)),
                              (b(i), a(i+2,t)), (b(i), a(i+3,t))])
        cut = [(b(i), a(i+2,0)) for i in (0,m//5)]
        cut += [(a(i,0), b(i)) for i in (2*m//5,3*m//5,4*m//5)]
    for e in cut:
        edges.remove(e)
    bs = [u for u,v in cut[:2]]
    aa = [u for u,v in cut[2:]]
    weights = {i:(i,F(1)) for i in range(size)}
    J = n//2
    slots = {2:[], 4:[]}
    for t, (_, v) in enumerate(cut):
        last = v
        scale = F(1)
        for k in range(2*n):
            j = k//2
            w = len(d)
            d.append(6-d[last])
            scale /= d[w]
            weights[w] = (v,scale)
            edges.append((w,last))
            last = w
            if j < J:
                if d[w] == 4:
                    edges.extend((u,w) for u in aa)
                else:
                    edges.append((bs[0] if j == 0 and t in (2,3) else bs[1], w))
            else:
                slots[6-d[w]].extend([w]*(d[w]-1+int(k == 2*n-1)))
    deg = Counter(u for u,v in edges)
    for group, pool in [(A, slots[2]), (B, slots[4])]:
        for u in group:
            while deg[u] < d[u]+1 or (d[u]==4 and deg[u]%2==0):
                edges.append((u,pool.pop()))
                deg[u] += 1
        stride = 1 if group is A else 2
        assert len(pool)%stride == 0
        for i,w in enumerate(pool):
            edges.append((group[(i//stride)%len(group)],w))
    inc = Counter(v for u,v in edges)
    out = Counter(u for u,v in edges)
    assert all(inc[i] == d[i] for i in range(len(d)))
    assert all(out[u] >= 3 for u in A)
    assert all(out[u] >= 5 and out[u]%2 for u in B)
    assert all(out[u] == 1 for u in range(size,len(d)))
    assert all(d[u]+d[v] == 6 for u,v in edges)
    matrix = [[F(0)]*(size+1) for _ in range(size)]
    for u in range(size):
        matrix[u][u] = F(d[u])
    for u,v in edges:
        if u < size:
            target, factor = weights[v]
            matrix[u][target] -= factor
    assert all(sum(row[i] for row in matrix) == 0 for i in range(size))
    matrix[-1] = [F(1)]*size+[F(size)]
    top = solve(matrix)
    assert min(top) > 0
    h = [top[weights[i][0]]*weights[i][1] for i in range(len(d))]
    mass = [F(0)]*len(d)
    for u,v in edges:
        mass[u] += h[v]
    assert all(mass[i] == d[i]*h[i] for i in range(len(d)))
    unit = lcm(*(v.denominator for v in h))
    return edges, [int(v*unit) for v in h], unit, size


def tree_check(edges, h, K):
    """Maximum excess of each size on the universal cover, via tree knapsack."""
    adj = defaultdict(list)
    for i,(u,v) in enumerate(edges):
        adj[u].append((v, i, h[v]))
        adj[v].append((u, i, h[v]))
    dp = {}
    maxima = []
    for s in range(1,K+1):
        best = None
        for u,neighbors in adj.items():
            for skip in [-1]+[i for v,i,c in neighbors]:
                options = {1:-h[u]}
                for v,i,c in neighbors:
                    if i == skip:
                        continue
                    nxt = options.copy()
                    for taken,val in options.items():
                        for j in range(1,s-taken+1):
                            branch = dp[v,i,j]
                            if branch is not None:
                                score = val+c+branch
                                if taken+j not in nxt or score > nxt[taken+j]:
                                    nxt[taken+j] = score
                    options = nxt
                dp[u,skip,s] = options.get(s)
                if skip == -1 and s in options:
                    best = options[s] if best is None else max(best,options[s])
        assert best is not None
        maxima.append(best)
    return maxima


if __name__ == "__main__":
    star_and_chain()
    sieve()
    for m,n,sidon,first in ((30,30,False,6),(160,100,True,9)):
        E, H, U, top = sample(m,n,sidon)
        dev = max(abs(x-U) for x in H[:top])
        print(f"n={n}, vertices={len(H)}, arrows={len(E)}, exact balances OK",flush=True)
        assert dev*8**(n//2-2) < U
        assert max(H) > 8**(n-1)*min(H)
        best = tree_check(E,H,first)
        print(f"  top error < 8^-{n//2-2}, height ratio > 8^{n-1}")
        print("  signs of the maximum tree excess in order of size:",
              ["-" if v<0 else "+" if v>0 else "0" for v in best])
        assert all(v<0 for v in best[:-1]) and best[-1] > 0
    print("Finite checks passed. No test proves the asymptotic claims or Fourier estimate.")
