#!/usr/bin/env python3
"""Exact small checks for the multiplicity lemma in Odd-perfect-large-factors.pdf.
Ordinary Python 3. The examples test finite inequalities only.
"""
from math import isqrt, comb
from itertools import combinations_with_replacement


def primes_up_to(t):
    flag = bytearray([1]) * (t+1)
    flag[0:2] = bytes(2)
    for p in range(2, isqrt(t)+1):
        if flag[p]:
            flag[p*p::p] = bytes(1+(t-p*p)//p)
    return [i for i in range(2,t+1) if flag[i]]


def require(b, description):
    if not b:
        raise ArithmeticError(description)


def run():
    # In the proof every source p is strictly below r^3.
    # Sampling primes below min(r^3, 50000) suffices here.
    sources = primes_up_to(50000)
    cases = hits = deep = 0
    best = (0, None)
    collision = None
    for r in primes_up_to(500):
        for j in primes_up_to(101):
            if j == 2 or (r-1) % j:
                continue
            cases += 1
            levels = {}
            for p in sources:
                if p >= r**3:
                    break
                if p%r==1 or pow(p,j,r)!=1:
                    continue
                hits += 1
                value = (p**j - 1)//(p-1)
                v = 0
                while value % r == 0:
                    value //= r
                    v += 1
                    levels.setdefault(v, []).append(p)
                require(1 <= v < 3*j, 'valuation range')
                if v > best[0]:
                    best = (v,(p,j,r))
            total = 0
            for v,ps in levels.items():
                if v < 3:
                    continue
                deep += len(ps)
                total += len(ps)
                k = v//3
                # Count products of at most k primes, allowing repeats.
                require(comb(len(ps)+k,k) <= j, 'multiplicative packing')
                require((len(ps)-1)*k*(k+1)<=2*j, 'quadratic bound')
                if len(ps)>1 and (collision is None or v>collision[0]):
                    collision = (v,j,r,ps[:5])
                if len(ps) >= 2 or k >= 2:
                    products = set()
                    for degree in range(k+1):
                        for tup in combinations_with_replacement(ps,degree):
                            value=1
                            for a in tup:
                                value*=a
                            require(value < r**v and pow(value,j,r**v)==1,'residue')
                            require(value not in products, 'uniqueness')
                            products.add(value)
            require(total<=9*j, 'all levels above the second')
    require(deep>0 and collision is not None, 'exercise nontrivial cases')
    print('Prime pairs (j,r) tested:',cases)
    print('Nontrivial roots at prime sources:',hits)
    print('Contributions from levels >= 3:',deep)
    print('Largest valuation, (p,j,r):',best)
    print('Shared level, j, r, sample sources:',collision)
    print('PASS for finite multiplicity checks only.')


if __name__=='__main__':
    run()
