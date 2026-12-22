"""LP2. Python 3.9+ standard library. Use ordinary mode with assertions enabled.
Finite arithmetic tests only. No test of the general Vojta assumption.
"""
from math import gcd, isqrt, prod
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
LIMIT = 250_000
spf = list(range(LIMIT+2))
for p in range(2, isqrt(LIMIT+1)+1):
    if spf[p] == p:
        for j in range(p*p, LIMIT+2, p):
            if spf[j] == j:
                spf[j] = p
primes = [p for p in range(2, LIMIT+2) if spf[p] == p]


def components(t):
    while t > 1:
        p = spf[t]
        z = 1
        while t % p == 0:
            z *= p
            t //= p
        yield p, z*z


def factor(n):
    assert 0 < n < (LIMIT+2)**2
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            k = 0
            while n % p == 0:
                k += 1
                n //= p
            yield p,k
    if n != 1:
        yield n,1


@lru_cache(maxsize=None)
def local(p, m):
    sig = (m*p-1)//(p-1)
    facts = tuple(factor(sig))
    assert prod(x**e for x,e in facts) == sig
    return sig, facts


def square_experiment():
    counts = dict(regular_parts=0, deficient=0, q_candidates=0,
                  euler_tests=0, below_min=0, square_below_min=0)
    hits = []
    for t in range(3, LIMIT+1, 2):
        fs = list(components(t))
        if len(fs) < 2:
            continue
        counts["regular_parts"] += 1
        s = t*t
        b = min(m for p,m in fs)
        sig = prod(local(p,m)[0] for p,m in fs)
        if sig >= 2*s:
            continue
        counts["deficient"] += 1
        base_num = sig//gcd(sig,s)
        # If q does not divide sig, base_num divides the new odd numerator.
        # A failure here would require a separate analysis for unlisted q.
        assert base_num >= b
        qs = {q for p,m in fs for q,e in local(p,m)[1]
              if q % 4 == 1 and s % q}
        for q in sorted(qs):
            counts["q_candidates"] += 1
            r = sig
            while r % q == 0:
                r //= q
            qpart = sig//r
            # D < 2A < 2b and q^alpha divides qpart * D.
            w = q
            while w < 2*b*qpart:
                h = (q*w-1)//(q-1)
                assert h % 4 == 2 and h % q == 1
                if sig*h >= 2*s*w:
                    break  # ratio strictly increases with alpha
                counts["euler_tests"] += 1
                g = gcd(s*w,sig*h)
                A = sig*h//(2*g)
                D = s*w//g
                assert gcd(2*A,D) == 1 and D < 2*A and w % q == 0
                if A < b:
                    counts["below_min"] += 1
                    counts["square_below_min"] += int(isqrt(A)**2 == A)
                    hits.append((t,q,w,b,A,D,s*w))
                w *= q**4
    print("Square-root cutoff inclusive",LIMIT)
    print(counts)
    print("All small numerators (t,q,q^alpha,b,A,D,m)",hits)
    assert counts["square_below_min"] == 0
    assert (32279,30941,30941,28561,17577,32279,32279**2*30941) in hits


def pair_experiment():
    # F values factored independently of any OPN; no OPN is assumed here.
    data = {}
    stats = [0,0,0]
    for x in primes:
        if x < 3 or x > 30000:
            continue
        val = x*x+x+1
        f = dict(factor(val))
        r = prod(f)
        sf = prod(p for p,e in f.items() if e % 2)
        assert r*r <= val*sf and isqrt(val//sf)**2 * sf == val
        data[x] = (r, sf, f)
    for x,(rx,sx,fx) in data.items():
        sons = [y for y,e in fx.items() if e == 2]
        stats[2] += int(len(sons) >= 2)
        for y,e in fx.items():
            if y not in data:
                continue
            stats[0] += 1
            stats[1] += int(e == 2)
            ry,sy,fy = data[y]
            contact = prod(set(fx) | set(fy) | {x,y})
            assert contact <= x*rx*ry  # y already counted in F(x)
            assert contact**2 <= x*x*(x*x+x+1)*(y*y+y+1)*sx*sy
    print("Linked prime pairs through 30000, exact double links, branching sources",stats)
    assert 653*653+653+1 == 7*13**2*19**2
    print("F(653) factors",data[653][2])


def tree_test():
    # Exact abstract recurrence with b children and depth b.
    # Every child fraction is < 1/b, yet total/root grows at least b.
    for b in range(2,61):
        z = total = 1
        for _ in range(b):
            prior = z
            z = 1+b*z
            total = z+b*total
            assert b*prior < z
        assert total >= b*z
    print("Abstract branching examples 2 through 60 checked")


if __name__ == "__main__":
    pair_experiment()
    tree_test()
    square_experiment()
    print("PASS. Exact finite checks only.")
