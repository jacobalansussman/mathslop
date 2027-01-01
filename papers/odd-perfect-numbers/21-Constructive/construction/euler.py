"""Necessary conditions on the Euler prime power of an odd perfect number.

Run with assertions and SymPy. No upper bound on the remaining square.
An undecided row is simply one the current tests do not exclude.
"""
from collections import Counter
from math import prod
from sympy import factorint, isprime, primerange


def factors(n):
    result = {int(p): int(v) for p, v in factorint(n).items()}
    assert prod(p**v for p, v in result.items()) == n
    assert all(p < 2**64 and isprime(p) for p in result)
    return result


def sigma(p, v):
    return (p**(v+1)-1)//(p-1)


def classify(q, a):
    # D | Y since sigma(q^a)/2 is coprime to q.
    A, D = q**a, sigma(q, a)//2
    assert q % 4 == a % 4 == D % 2 == 1
    required = Counter(factors(D))
    fixed = {}
    while True:
        if required[q] > a or any(required[p] > e for p, e in fixed.items()):
            return 'excess'
        low = {p: 2*((v+1)//2) for p, v in required.items() if p != q}
        left = D * prod(sigma(p, e) for p, e in low.items())
        right = A * prod(p**e for p, e in low.items())
        if left > right:
            return 'over' if fixed else 'initial-over'
        if left == right:
            raise AssertionError(('Check perfect candidate', q, a, low))
        # Any increase would overshoot the target, so these rows are fixed.
        frozen = {p:e for p, e in low.items() if p not in fixed
                  and left*sigma(p, e+2) > right*sigma(p, e)*p**2}
        if not frozen:
            return 'undecided'
        for p, e in frozen.items():
            fixed[p] = e
            s = sigma(p, e)
            if s >= 2**64:
                return 'size-stop'
            required.update(factors(s))


def report(pairs):
    c = Counter(classify(p,a) for p,a in pairs)
    print('cases', sum(c.values()), dict(sorted(c.items())))


def higher():
    for q in primerange(5, 10000):
        if q**5 >= 2**62:
            return
        if q % 4 == 1:
            a = 5
            while q**a < 2**62:
                yield q, a
                a += 4


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    print('Euler prime q < 10^6, exponent 1')
    report((p,1) for p in primerange(5, 10**6) if p % 4 == 1)
    print('Euler prime power q^a < 2^62, a >= 5, q = a = 1 mod 4')
    report(higher())
