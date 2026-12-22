"""Exact finite checks for TB4. Python 3.9+, assertions enabled."""
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("assertions required")


def valuation(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def sigma_prime_power(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def matrix_countermodel():
    # Rows are target roots (3,5,7), columns are source root subtrees.
    roots = (3, 5, 7)
    M = ((1, 0, 5), (0, 1, 1), (3, 1, 0))
    exponents = tuple(sum(row) for row in M)
    assert exponents == (6, 2, 4)
    d = tuple(exponents[i] - M[i][i] for i in range(3))
    assert d == (5, 1, 4)
    coff = tuple(prod(roots[i] ** M[i][j] for i in range(3) if i != j)
                 for j in range(3))
    assert coff == (343, 7, 1215)
    assert roots[0] ** d[0] < coff[0] < 2 * roots[0] ** d[0]
    assert roots[1] ** d[1] < coff[1] < 2 * roots[1] ** d[1]
    assert coff[2] < roots[2] ** d[2] < 2 * coff[2]
    assert prod(coff) == prod(roots[i] ** d[i] for i in range(3))
    for mask in (1, 2, 3):
        inside = [i for i in range(2) if mask >> i & 1]
        outside = [i for i in range(3) if i not in inside]
        incoming = prod(roots[i] ** sum(M[i][j] for j in outside)
                        for i in inside)
        outgoing = prod(roots[i] ** sum(M[i][j] for j in inside)
                        for i in outside)
        assert incoming + 2 <= outgoing < 2 * incoming
        assert gcd(incoming, outgoing) == 1
        assert isqrt(incoming) ** 2 != incoming
    # Strong connectivity, checked by transitive closure.
    reach = [[i == j or M[i][j] > 0 for j in range(3)] for i in range(3)]
    for k in range(3):
        for i in range(3):
            for j in range(3):
                reach[i][j] |= reach[i][k] and reach[k][j]
    assert all(map(all, reach))
    print("Three-root countermodel passed", roots, M, coff)


def reciprocal_and_boundary_examples():
    cases = 0
    for p in range(3, 300, 2):
        if not is_prime(p):
            continue
        for q in range(5, 300, 4):
            if p == q or not is_prime(q):
                continue
            for a in range(2, 22, 2):
                for alpha in range(1, 18, 4):
                    k = min(a, valuation(sigma_prime_power(q, alpha), p))
                    ell = min(alpha, valuation(sigma_prime_power(p, a), q))
                    if not k or not ell:
                        continue
                    cases += 1
                    assert 3 * k * ell < a * alpha
                    u, e = a - k, alpha - ell
                    B = p ** u * q ** e
                    A0 = sigma_prime_power(p, a) // q ** ell
                    D0 = sigma_prime_power(q, alpha) // (2 * p ** k)
                    C = A0 * D0
                    assert gcd(B, C) == 1
                    assert (B * sigma_prime_power(p, a) *
                            sigma_prime_power(q, alpha) ==
                            2 * C * p ** a * q ** alpha)
                    assert B ** 3 > min(p ** a, q ** alpha) ** 2
    assert cases
    print("Mutually linked external pairs checked", cases)


def parity_elimination():
    M = ((1, 0, 5), (0, 1, 1), (3, 1, 0))
    remaining = [0, 1]
    order = []
    while remaining:
        eligible = [i for i in remaining
                    if sum(M[i][j] for j in remaining) % 2]
        assert eligible
        i = eligible[0]
        outside = [j for j in range(3) if j not in remaining]
        assert sum(M[i][j] for j in outside) % 2
        order.append(i)
        remaining.remove(i)
    assert order == [0, 1]
    print("Parity elimination order passed", order)


if __name__ == "__main__":
    matrix_countermodel()
    reciprocal_and_boundary_examples()
    parity_elimination()
    print("PASS. Finite checks and abstract countermodel only.")
