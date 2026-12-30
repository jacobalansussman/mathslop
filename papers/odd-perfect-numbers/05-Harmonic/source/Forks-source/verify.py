"""Run with python3 verify.py. Finite checks only, no external packages."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod


def check(condition):
    if not condition:
        raise ArithmeticError("check failed")


def G(x):
    return x*x+x+1


def S(a, p):
    return (p**(a+1)-1)//(p-1)


def prime_factors_under_1000():
    return [p for p in range(3, 1000, 2)
            if all(p % j for j in range(2, int(p**0.5)+1))]


def merger_test():
    primes = prime_factors_under_1000()
    count = [0, 0]
    for y in primes[1:]:
        hits = [x for x in primes if not G(x) % y]
        for x, z in combinations(hits, 2):
            A, B = G(x)//y, G(z)//y
            sign = int((x-z) % y != 0)
            num = x+z+1 if sign else x-z
            k, r = divmod(num, y)
            check(r == 0 and k != 0)
            check(k**4*y*y-2*k*k*(A+B)*y+(A-B)**2+3*k*k == 0)
            count[sign] += 1
    check(min(count) > 0)
    print("Section 3, same and opposite root pairs", count)


def derivative_test():
    rows = 0
    # Values at t=0 with x'=G(x)/y, y'=g, y''=r. Compute delta'
    # directly by the quotient rule on delta=(G'(x)-b*g)/y.
    for x, y, g, r, b, d in product(range(1, 8), range(1, 7),
                                     [-3, -1, 2, 5], [-2, 0, 3], [1, 2], [1, 2]):
        U = Q(G(x), y)
        delta = Q(2*x+1-b*g, y)
        d_delta = (2*U-b*r-delta*g)/y
        C = delta**2-2*d_delta
        M = Q(g**d, G(y)**(d-1))
        tau = Q(d*r, g) - Q((d-1)*(2*y+1)*g, G(y))
        check(b*b*g*g+2*(b-1)*delta*y*g+C*y*y-2*b*y*r+3 == 0)
        if d == 1:
            check(r == tau*g)
        else:
            check(g*g == M*G(y) and 2*r == tau*g+M*(2*y+1))
            h = (2*(b-1)*delta*y*g+C*y*y-b*y*(tau*g+M*(2*y+1)))
            check(b*b*M+3 == -h-b*b*M*y*(y+1))
        res = C*C-3*C+9
        check(res > 0)
        check((C*y*y+3)*(C*y+3)-res == (C*C*(y-1)+3*C)*G(y))
        rows += 1
    print("Section 4, exact rational derivative and resultant tests", rows)


def graph_test():
    # Examples are ordinary odd integers. No perfection assumption.
    # Work with exp(J_T), so no logarithm or rounding is needed.
    cases = zero = 0
    for a in product([2, 4, 6], repeat=4):
        exponents = dict(zip([3, 7, 13, 19], a))
        exponents.update({5: 1, 11: 2, 31: 2, 61: 2, 97: 2, 127: 2})
        ps = set(exponents)
        sums = {p: S(e, p) for p, e in exponents.items()}
        n = prod(p**e for p, e in exponents.items())
        sigma = prod(sums.values())
        D = n//gcd(n, sigma)
        U = sigma//gcd(n, sigma)
        check(U*n == D*sigma)
        for size in range(4):
            for take in combinations(sorted(ps-{5}), size):
                omitted = {5, *take}
                remaining = ps-omitted
                Jexp = 1
                unkept = 1
                outside = 1
                triples = set()
                for p in remaining:
                    targets = sorted(q for q in remaining if sums[p] % q == 0)
                    triples.update((p, q, r) for q, r in combinations(targets, 2))
                    Jexp *= prod(targets[:-1])
                    residue = sums[p]
                    for q in ps:
                        if residue % q == 0:
                            if q in remaining and q != targets[-1]:
                                unkept *= q
                            while residue % q == 0:
                                residue //= q
                    outside *= residue
                check(U % outside == 0 and Jexp == unkept)
                check((Jexp == 1) == (not triples))
                zero += int(Jexp == 1)
                cases += 1
    check(0 < zero < cases)
    print("Graph deletions tested", cases, "without any remaining triples", zero)


def path_test():
    # The derivative product in Section 7 at a return prime q.
    # Each example is a local path, not a closed solution of the equations.
    count = 0
    for t in prime_factors_under_1000():
        q = G(t)
        if any(q % k == 0 for k in range(2, int(q**0.5)+1)):
            continue
        for a in [2, 4, 6, 10]:
            d = sum(i*q**(i-1) for i in range(1, a+1))
            check((S(a, q)-1) % q == 0)
            check(0 < 2*t+1 < q and gcd(q, d*(2*t+1)*t) == 1)
            count += 1
    check(count > 0)
    print("Return-prime derivative tests", count)


if __name__ == "__main__":
    merger_test()
    derivative_test()
    graph_test()
    path_test()
