"""Exact finite controls for the escape proof. No odd perfect examples assumed."""
from fractions import Fraction as F
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def arithmetic():
    # Initial congruences, E=13, v=7. No tuning or gap claim is made here.
    good = 0
    for i in range(1, 3001):
        t = 4 * 3 * 5 * 7 * 11 * i - 1
        if not prime(t):
            continue
        g = t * t + t + 1
        if g % 13 or g % (13**2) == 0:
            continue
        assert all(g % p for p in (2, 3, 5, 7, 11))
        n = (t - 1) // 2
        assert pow(7, n, t) == 1
        # Compute the exact valuation of (7^n-1)/6 by modular powers.
        u = 1
        while pow(7, n, t**(u + 1)) == 1:
            u += 1
        assert 2 * u < t
        q = F(3, t)
        assert F(1, n - 1) <= 3 * q / 4
        assert F(u, 3 * t**3) < F(1, 6 * t**2)
        good += 1
    assert good > 10
    return good


def mv(matrix, f):
    return [sum(a * b for a, b in zip(row, f)) for row in matrix]


def stationary(P):
    n = len(P)
    assert all(min(row) >= 0 and sum(row) == 1 for row in P)
    A = [[P[i][j] - (i == j) for i in range(n)] + [F(0)]
         for j in range(n - 1)] + [[F(1)] * (n + 1)]
    for j in range(n):
        k = next(k for k in range(j, n) if A[k][j])
        A[j], A[k] = A[k], A[j]
        A[j] = [v / A[j][j] for v in A[j]]
        for k in range(n):
            if k != j and A[k][j]:
                A[k] = [v - A[k][j] * u for v, u in zip(A[k], A[j])]
    mu = [row[-1] for row in A]
    assert min(mu) > 0 and sum(mu) == 1
    assert mv(list(zip(*P)), mu) == mu
    return mu


def model(m, b, mode):
    # Synthetic supply counts, retaining the queue edge pattern and the
    # exponential weight inequalities. They are not prime factorizations.
    q = F(1, b)
    n = 2 * m + 1
    a = [1]
    f = [F(1)]
    R = [[0] * n for _ in range(n)]
    for i in range(1, m + 1):
        v, t = 2 * i - 1, 2 * i
        k, u = 1 + (i + mode) % 4, 1 + (2 * i + mode) % 3
        if i == 1:
            k = 1
        # V receives its old copies at birth, T receives copies from V.
        R[v][(mode * i + 2) % v] = k
        R[t][v] = u
        # The front S is E once, then V1. Before the last stage V1
        # has sufficient unused demand in each finite control.
        R[0 if i == 1 else 1][t] = 1
        a.extend([4 * k * b ** (2 * i - 1), 16 * u * b ** (4 * i)])
        f.extend([q ** (2 * i - 2), q ** (2 * i - 1)])
    K = [[F(z, a[i]) for z in row] for i, row in enumerate(R)]
    s = list(map(sum, K))
    assert min(s) > 0 and max(s) == 1
    assert all(lhs <= q * rhs for lhs, rhs in zip(mv(K, f), f))
    # First return, with missing transitions killed at the boundary.
    path = [F(1)] + [F(0)] * (n - 1)
    weighted = F(0)
    for step in range(1, 14):
        path = mv(list(zip(*K)), path)
        assert step >= 3 or not path[0]
        weighted += path[0] * b**step
        path[0] = F(0)
        assert weighted + b**step * sum(x * y for x, y in zip(path, f)) <= 1
    # Complete the chain by taking every deficit to a new vertex returning to E.
    extension = [row + [1 - s[i]] for i, row in enumerate(K)]
    extension.append([F(1)] + [F(0)] * n)
    ext_pi = stationary(extension)
    assert ext_pi[-1] >= (1 - q**3) * ext_pi[0]
    # Self-loops and row conditioning.
    P = [row.copy() for row in K]
    for i in range(n):
        P[i][i] += 1 - s[i]
    pi = stationary(P)
    assert pi[v] * a[t] * k == pi[t] * a[v] * u
    Q = [[z / s[i] for z in row] for i, row in enumerate(K)]
    mu = stationary(Q)
    z = sum(x * y for x, y in zip(s, pi))
    assert all(m * z == x * y for m, x, y in zip(mu, s, pi))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("Initial prime congruences and valuations", arithmetic())
    cases = 0
    for length in range(1, 7):
        for b in (5, 8):
            for mode in range(4):
                model(length, b, mode)
                cases += 1
    print("Synthetic killed prefixes with three completions", cases)
