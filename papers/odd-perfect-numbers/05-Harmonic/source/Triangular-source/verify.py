"""Checks for Triangular.md. Standard Python 3.10+, run without -O.
Finite checks do not establish the higher abc or logarithmic frame inputs.
"""
from itertools import product
from math import gcd, prod


def valuations(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def check_tuples():
    count = 0
    for s in range(1, 6):
        for Y in product((2, 3, 4, 5, 7, 9, 25), repeat=s):
            z = [1]
            for y in Y:
                z.append(sum(z)*(y-1))
            assert sum(z) == prod(Y)
            z.append(-prod(Y))
            assert sum(z) == 0 and max(map(abs, z)) == prod(Y)
            assert gcd(*z) == 1
            for j, y in enumerate(Y, 1):
                assert sum(z[:j+1]) == sum(z[:j])*y
            actual = set().union(*(valuations(abs(v)) for v in z))
            assert actual == set().union(*(valuations(y*(y-1)) for y in Y))
            count += 1
    return count


def extract(matrix, cutoff):
    rows = set(range(len(matrix)))
    order = []
    while rows:
        eligible = [(sum(matrix[j][q] > 0 for j in rows), i, q)
                    for i in rows for q, e in enumerate(matrix[i])
                    if 0 < e <= cutoff]
        if not eligible:
            break
        degree, i, q = min(eligible)
        order.append((i, q))
        previous = len(rows)
        rows = {j for j in rows if not matrix[j][q]}
        assert previous-len(rows) == degree
    for j, (i, q) in enumerate(order):
        assert 1 <= matrix[i][q] <= cutoff
        assert all(not matrix[l][q] for l, _ in order[j+1:])
    return len(order)


def check_tables():
    count = 0
    for flat in product(range(4), repeat=9):
        m = [flat[i:i+3] for i in (0, 3, 6)]
        for cutoff in (1, 2):
            assert extract(m, cutoff) <= 3
            count += 1
    return count


def check_values():
    for x in range(2, 20_002):
        S = x*x+x+1
        e = valuations(S)
        c = prod(q for q in e if e[q] % 2)
        U = prod(q**(e[q]//2) for q in e)
        R = prod(q for q in e if e[q] > 1)
        assert c*U*U == S and U % R == 0
        assert gcd(U, 2*x+1) == gcd(3, U) == 1
        single = prod(q for q in e if e[q] == 1)
        excess = prod(q**(e[q]-2) for q in e if e[q] >= 3)
        assert excess*prod(e)**2 == S*single
        for q in e:
            if q > c:
                assert (c*U) % q == 0 and U % q == 0
    return 20_000


def check_reductions():
    # Check only the modular implications used in Section 4. These
    # examples are residue data, not solutions of both Pell equations.
    count = 0
    for M in range(5, 400):
        if gcd(M, 6) != 1:
            continue
        for X in range(M):
            if (X*X+3) % M:
                continue
            for V in range(1, 10):
                if gcd(V, M) != 1:
                    continue
                root = pow(V, -1, M)
                assert root**2*V**2 % M == 1
                plus, minus = 1+2*V*root, 1-2*V*root
                assert plus % M == 3 and minus % M == M-1
                for m, n in product(range(1, 5), (-3, -2, -1, 1, 2, 3)):
                    diff = (pow(plus, 2*m, M)-pow(minus, 2*m, M))*pow(X, -2*n, M)
                    assert (diff**2 - (3**(2*m)-1)**2*pow(3, -2*n, M)) % M == 0
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Telescoping tuples:", check_tuples())
    print("Table and cutoff pairs:", check_tables())
    print("Quadratic inputs:", check_values())
    print("Modular reductions:", check_reductions())
