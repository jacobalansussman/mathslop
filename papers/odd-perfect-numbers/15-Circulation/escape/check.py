"""Exact controls for the Euler cofactor and excursion argument."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt
from random import Random


def check(x):
    if not x:
        raise ArithmeticError("Euler excursion check failed")


def local():
    primes = [n for n in range(3, 10000, 2)
              if all(n % d for d in range(3, isqrt(n)+1, 2))]
    qs = [q for q in primes if q % 4 == 1]
    cases = Counter()
    tests = 0
    for p in primes[:100]:
        for a in range(2, 101, 2):
            pa = p**a
            s = (p*pa-1)//(p-1)
            for q in qs:
                if s % q or s % (q*q) == 0:
                    continue
                m = s//q
                k = 0
                while (q+1) % p**(k+1) == 0:
                    k += 1
                cases[k, m == 1] += 1
                pk = p**k
                C = (q+1)//(2*pk)
                check(k <= a and gcd(C*m, p) == 1)
                if k:
                    t, r = divmod((p-1)*m-1, pk)
                    check(r == 0 and t % 2 == 1 and t >= p-2)
                    if p == 3:
                        check(t >= 3)
                    if k == 1:
                        check(m >= 2*p-1)
                if m > 1:
                    check(m*m*pa > 3*pk*s)
                # W is a formal odd integer. No claim on sigma(X).
                for W in (1, 3, 5, 9):
                    X = C*m*W
                    N = q*pa*X
                    check(N*2*q*pk*s == q**3*(q+1)*m*m*W*pa)
                    if m == W == 1:
                        check(k == 0 and 2*N < q**3 and X % p == 1)
                    else:
                        check(N > q**3)
                        if k:
                            check((m*m*W)**a*pa**k >= (3*pk)**a*s**k)
                        else:
                            check(m*m*W >= 3)
                    tests += 1
    check(cases[2, False] > 0 and cases[0, True] > 0)
    return dict(sorted(cases.items())), tests


def solve(A, b):
    n = len(b)
    rows = [list(map(Q, row))+[Q(rhs)] for row, rhs in zip(A, b)]
    for i in range(n):
        j = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def chains():
    # Rational flows with one deterministic first hop, plus internal cycles.
    rng = Random(307)
    tests = 0
    for n in range(3, 10):
        for rep in range(10):
            M = [[0]*n for _ in range(n)]
            for i in range(2, n):
                w = rng.randrange(1, 21)
                M[0][1] += w+2
                M[1][i] += w+1
                M[i][0] += w
            if rep % 2:
                M[0][1] += 4
                M[1][0] += 4
            for _ in range(rep//2):
                i, j = rng.sample(range(1, n), 2)
                M[i][j] += 3
                M[j][i] += 3
            h = list(map(sum, M))
            b = [sum(col)-x for x, col in zip(h, zip(*M))]
            check(b[0] < 0 and min(b[1:]) > 0 and sum(b) == 0)
            P = [[Q(v, x) for v in row] for row, x in zip(M, h)]
            A = [[int(i == j)-P[i][j] for j in range(n)] for i in range(n)]
            t = solve([[1]+[0]*(n-1)]+A[1:], [0]+[1]*(n-1))
            pi = solve([[1]*n]+list(zip(*A))[1:], [1]+[0]*(n-1))
            L = 1+t[1]
            check(pi[0]*L == 1 and t[1] >= 2-P[1][0])
            check(h[0]*L == sum(h)+sum(x*y for x, y in zip(b, t)))
            if rep == 0:
                check(L == 3)
            tests += 1
    return tests


if __name__ == "__main__":
    print("Local pairs by (k, m=1), cofactor tests", *local())
    print("Independent rational stationary and hitting-time solves", chains())


def unique_prime_values():
    # Possibly composite outputs included. A duplicate gives a stronger test.
    limit = 10**7
    values = {}
    for x in range(3, isqrt(limit)+1, 2):
        if any(x % d == 0 for d in range(3, isqrt(x)+1, 2)):
            continue
        s = 1+x+x*x
        while s <= limit:
            values.setdefault(s, set()).add(x)
            s = s*x*x+1+x
    repeated = [v for v, xs in values.items() if len(xs) > 1]
    print("Repunit values up to ten million and duplicates", len(values), repeated)
    for v in repeated:
        check(any(v % k == 0 for k in range(2, isqrt(v)+1)))
    check((Q(24)+Q(limit, 48))/999999 < Q(1, 4))
    check(2*(Q(116, 90)-1)/(Q(116, 90)+1) > Q(1, 4))


if __name__ == "__main__":
    unique_prime_values()
