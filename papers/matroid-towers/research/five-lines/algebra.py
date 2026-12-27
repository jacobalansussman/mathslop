"""Exact integer checks of the two-operator decoder in Section 3.
Run with Python 3, standard library only, with assertions enabled.
Coordinates are ordered by block, power, shift layer and inner coordinate.
"""
from collections import defaultdict

if not __debug__:
    raise RuntimeError("enable assertions")

# Polynomials in one central indeterminate, constant coefficient first.
def poly(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def plus_one(a):
    return [a[0]+1] + a[1:]

# Sparse integer matrices, indexed by (power position, layer, inner index).
def add(A, B, scale=1):
    C = A.copy()
    for ij, v in B.items():
        w = C.get(ij, 0) + scale*v
        if w:
            C[ij] = w
        else:
            C.pop(ij, None)
    return C

def mul(A, B):
    rows = defaultdict(list)
    for (i, j), v in B.items():
        rows[i].append((j, v))
    C = defaultdict(int)
    for (i, k), v in A.items():
        for j, w in rows[k]:
            C[i, j] += v*w
    return {ij: v for ij, v in C.items() if v}

def check(g, layers):
    u = [0, -1, 1]
    f1 = plus_one(u)
    f2 = plus_one(poly(u, f1))
    q = poly(f1, f2)
    for _ in range(g):
        q = poly(q, u)
    f3 = plus_one(q)
    F = [f1, f2, f3]
    assert all(f[0] == f[-1] == sum(f) == 1 for f in F)
    d = [len(f)-1 for f in F]
    n = sum(d)
    starts = [0, d[0], d[0]+d[1]]
    coords = [(h, t) for h in range(layers) for t in range(2)]

    def E(i, j):
        return {((i, h, t), (j, h, t)): 1 for h, t in coords}

    def eye(i, size):
        return {ij: v for k in range(i, i+size) for ij, v in E(k, k).items()}

    I = eye(0, n)
    X = {}
    for start, size, f in zip(starts, d, F):
        for j in range(size-1):
            X = add(X, E(start+j+1, start+j))
        for j in range(size):
            X = add(X, E(start+j, start+size-1), -f[j])

    def evaluate(f):
        out = {}
        for c in reversed(f):
            out = add(mul(out, X), I, c)
        return out

    # f3=1 mod f1,f2 and f2=1 mod f1.
    Q3 = add(I, evaluate(f3), -1)
    Q2 = mul(add(I, Q3, -1), add(I, evaluate(f2), -1))
    Q1 = add(add(I, Q3, -1), Q2, -1)
    Q = [Q1, Q2, Q3]
    assert Q == [eye(i, m) for i, m in zip(starts, d)]

    Z = [[[0, 1], [0, 0]], [[0, 0], [1, 0]]]
    Z += [[[i, 2*i+1], [-i*i, 3-i]] for i in range(2, g)]
    Z = Z[:g]

    def entry(i, j, z):
        return {((i, h, t), (j, h, l)): z[t][l]
                for h, t in coords for l in range(2) if z[t][l]}

    Y = {((i, h+1, t), (i, h, t)): 1
         for i in range(n) for h, t in coords if h+1 < layers}
    edges = [(0, 1), (1, 0), (1, 2), (2, 1)]
    for i, j in edges:
        Y = add(Y, E(starts[i], starts[j]))
    for i, z in enumerate(Z):
        Y = add(Y, entry(starts[2]+i, 0, z))

    # The decoder below uses only X, Y, the identity and integer arithmetic.
    def port(i, j):
        return mul(mul(Q[i], Y), Q[j])

    to_zero = [mul(port(0, 1), port(1, 0)), port(1, 0),
               mul(port(2, 1), port(1, 0))]
    from_zero = [to_zero[0], port(0, 1), mul(port(0, 1), port(1, 2))]
    col, row = {}, {}
    for i, (a, size, f) in enumerate(zip(starts, d, F)):
        col[a] = to_zero[i]
        for j in range(1, size):
            col[a+j] = mul(X, col[a+j-1])
        row[a] = from_zero[i]
        last = a+size-1
        row[last] = add({}, mul(row[a], X), -1)
        for j in range(size-1, 0, -1):
            prev = add(mul(row[a+j], X), row[last], f[j])
            if j == 1:
                assert prev == row[a]
            else:
                row[a+j-1] = prev

    def unit(i, j):
        return mul(col[i], row[j])

    for i in range(n):
        for j in range(n):
            assert unit(i, j) == E(i, j)
    recovered = []
    data = port(2, 0)
    for i, z in enumerate(Z):
        out, expected = {}, {}
        for j in range(n):
            out = add(out, mul(mul(unit(j, starts[2]+i), data), unit(0, j)))
            expected = add(expected, entry(j, j, z))
        assert out == expected
        recovered.append(out)
    if g > 1:
        A, B = recovered[:2]
        assert mul(A, B) != mul(B, A)
    print(f"g={g}, layers={layers}, width={2*layers*n}, "
          f"projectors=3, matrix units={n*n}, recovered={g}")

for g, layers in [(1, 2), (2, 3), (5, 4), (10, 5)]:
    check(g, layers)
