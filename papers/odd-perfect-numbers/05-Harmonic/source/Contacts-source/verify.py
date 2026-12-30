"""Finite checks and small counterexamples to stronger statements in Contacts.md.
Python 3, standard library, no optimization flags. No conjectural constants used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, log


def radical(n):
    assert n > 0
    p, r = 2, 1
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r*n


def prime(p):
    return p > 1 and all(p % t for t in range(2, 1+int(p**.5)))


def geom(x, a):
    return (x**(a+1)-1)//(x-1)


def cycles(bound=1000):
    primes = [p for p in range(3, bound+1, 2) if prime(p)]
    edges = defaultdict(list)
    for p in primes:
        for a in (1, 2, 4, 6):
            for q in primes:
                if geom(p, a) % q == 0:
                    edges[p].append((q, a))

    def visit(path, lengths):
        p = path[-1]
        for q, a in edges[p]:
            if a % 2 and 1 in lengths:
                continue
            if q == path[0]:
                assert len(path) >= 2
                yield path, lengths+(a,)
            elif len(path)<4 and q>path[0] and q not in path:
                yield from visit(path+(q,), lengths+(a,))

    return [pair for p in primes for pair in visit((p,), ())]


def check_cycles():
    found = cycles()
    assert len(set(found)) == len(found)
    assert ((3, 13), (2, 2)) in found
    labels = set()
    for path, exps in found:
        assert 2 <= len(path) <= 4 and len(path) == len(exps)
        assert sum(a % 2 for a in exps) <= 1
        for p, a, q in zip(path, exps, path[1:]+path[:1]):
            output = sum(p**j for j in range(a+1))
            assert output % q == 0 and q <= 2*p**a
            labels.add(p)
    mersenne = sorted(p for p in labels if (p+1)&p == 0)
    print("exponent-labelled simple cycles:", len(found))
    print("distinct primes:", len(labels), "Mersenne examples:", mersenne)
    print("smallest log rad(p+1)/log p in this finite sample:",
          min((log(radical(p+1))/log(p), p) for p in labels))
    return sorted(labels)


def check_gcd(labels):
    tests = 0
    for p, v, w in product(labels, range(1, 30), range(1, 20)):
        u = v + w*p
        R = radical(u*v*w)
        if R % p == 0:
            assert R >= p
            continue
        g = gcd(u,v)
        assert w % g == 0
        a, b, c = u//g, v//g, w//g
        assert a-b == c*p and gcd(a,b) == 1
        assert Fraction(u,v)-1 == Fraction(c*p,b)
        assert R % radical(a*b*c) == 0
        tests += 1
    print("primitive reductions with p absent from radical:", tests)


def check_laurent():
    # Width after a monomial shift and multiplication. Use cancellation-prone
    # coefficients to test that highest and lowest terms cannot disappear.
    tests = 0
    for i,j in product(range(-2,3), repeat=2):
        for a,b,c,d in product((-1,1),repeat=4):
            f = {i:a, i+1:b, i+3:c}
            g = {j:c, j+2:d}
            h = defaultdict(int)
            for r,s in product(f,g):
                h[r+s] += f[r]*g[s]
            def width(m):
                support = [k for k,v in m.items() if v]
                return max(support)-min(support)
            assert width(h) == width(f)+width(g)
            tests += 1
    print("Laurent width tests:", tests)


if __name__ == "__main__":
    assert __debug__
    check_gcd(check_cycles())
    check_laurent()
