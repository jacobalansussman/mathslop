"""Finite consistency checks for Energy.md. Python 3.10+, assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import ceil

stats = Counter()


def prime(p):
    return p >= 2 and all(p % t for t in range(2, int(p**0.5)+1))


def energy(xs, mod=None):
    sums = Counter((x+y if mod is None else (x+y)%mod) for x,y in product(xs,repeat=2))
    return sum(t*t for t in sums.values())


def check(P):
    primes = [p for p in range(2,P+1) if prime(p)]
    for d in range(2,P):
        groups = {}
        for q in primes:
            if (q-1) % d:
                continue
            g = {i for i in range(1,q) if pow(i,d,q) == 1}
            assert len(g)==d
            groups[q] = g
        for q1,q2 in combinations(groups,2):
            A = [p for p in primes if p%q1 in groups[q1] and p%q2 in groups[q2]]
            if len(A)<2:
                continue
            B = {x*y for x,y in combinations_with_replacement(A,2)}
            assert len(B)==len(A)*(len(A)+1)//2
            lifts = Counter((b%q1,b%q2) for b in B)
            h = max(lifts.values())
            assert h <= ceil(Q(P**2,q1*q2))
            E = energy(B)
            assert E <= h**4 * energy(groups[q1],q1)*energy(groups[q2],q2)
            stats["common_target_pairs"] += 1
            second4 = 0
            for q,g in groups.items():
                r = sum(x%q in g for x in A)
                u = Counter(b%q for b in B)
                assert sum(u[i] for i in g) >= r*(r+1)//2
                # Exact nonzero moments by orthogonality.
                m2 = q*sum(v*v for v in u.values()) - len(B)**2
                m4 = q*energy(B,q) - len(B)**4
                assert m2 >= 0 and 4*d*(m2+len(B)**2) >= q*r**4
                assert m4*(q-1) >= m2**2
                second4 += m4
                stats["moment_tests"] += 1
            # The derivative term gives 8*pi, and 1+8*pi < 27.
            assert second4 <= 27*P**2*E


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    eps = Q(1,4000)
    upper = max(Q(49,20)*(Q(1,2)+eps),
                (104*(Q(1,2)+eps)-3*(1-2*eps))/40,
                (68*(Q(1,2)+eps)-5*(1-2*eps))/24)
    assert upper <= Q(49,40)+3*eps
    gap = Q(9,2)-77*eps - (Q(89,20)+22*eps)
    assert gap > 0
    for bound in [31,53,79,101,149,211,281,389]:
        check(bound)
    print("Exponent margin",gap)
    print(dict(sorted(stats.items())))
