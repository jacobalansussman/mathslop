#!/usr/bin/env python3
"""Independent brute-force version of A372031, straight from the definition,
compared with check.py.  Also tests the valuation identity directly and
greedy trees grown from other seeds."""
import random
from check import run, OEIS

def brute(n):
    a = [1, 2]
    for k in range(1, n+1):
        P = a[k]                                   # a(k+1); this list is 0-indexed
        x = 1
        while x in a or x*P in a or x*P == x: x += 1
        a += [x, x*P]
    return a

def v(x, p):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c

b = brute(1000)
a, _ = run(1000)
assert b == a[1:] and b[:59] == OEIS
print("brute force agrees with check.py on", len(b), "terms")

for p in (2, 3, 5, 7):
    for n in range(2, 1000, 37):
        S = lambda N: sum(v(b[m-1], p) for m in range(1, N+1))
        assert S(2*n) == v(2, p) + 2*sum(v(b[2*k], p) for k in range(1, n)) + S(n)
print("valuation identity ok")

pos = {x: i+1 for i, x in enumerate(b)}
m = 1
while m in pos: m += 1
print("all integers below", m, "appear among the first", len(b), "terms")

# greedy trees from random seeds of distinct integers >= 2
random.seed(1)
def seeded(seed, n):
    a = [None] + seed; used = set(seed); s = len(seed)//2; low = 1
    for k in range(s, n+1):
        P = a[k+1]
        while low in used: low += 1
        x = low
        while x in used or x*P in used or x*P == x: x += 1
        a += [x, x*P]; used |= {x, x*P}
    return used
worst = 0
for t in range(200):
    s = random.randint(1, 6); seed = random.sample(range(2, 60), 2*s)
    u = seeded(seed, 4000)
    miss = [x for x in range(1, 3500) if x not in u]
    worst = max(worst, len(miss))
    assert miss == [1], (seed, miss)
print("200 random seeds of integers >= 2: only 1 is missing below 3500")
