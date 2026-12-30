"""Complete odd-square search at Y <= 2^132 using reduced denominators."""
from bisect import bisect_right
from functools import lru_cache
from math import gcd, isqrt, prod

LIMIT = 1 << 132
DCAP = 1 << 11
TRIAL = 5000000
POWER = isqrt((2*DCAP-1)*LIMIT)
assert 2 * TRIAL**6 > 3 * LIMIT


def odd_primes(limit):
    sieve = bytearray([1]) * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return tuple(p for p in range(3, limit+1, 2) if sieve[p])


PRIMES = odd_primes(TRIAL)


def factors(n, y=1):
    """Factor odd n by trial, or reject the entire row y by necessary square size."""
    assert n >= 1 and n % 2 and (y == 1 or n * 2 < 3 * y)
    result = []
    c = n
    start = 0
    for cutoff in (64, 512, 4096, 16384, 65536, 262144, 1048576, TRIAL):
        stop = bisect_right(PRIMES, min(cutoff, isqrt(c)))
        for i in range(start,stop):
            p = PRIMES[i]
            if c % p == 0:
                e = 0
                while c % p == 0:
                    c //= p
                    e += 1
                result.append((p,e))
                if c < p*p:
                    break
        start = stop
        if c == 1:
            break
        if c <= cutoff**2:
            # The loop above stopped early only when c had to be 1 or prime.
            result.append((c,1))
            break
        if cutoff < 2*DCAP:
            continue
        # All primes in c exceed the largest possible numerator A.
        if y*c > LIMIT:
            return None
        r = isqrt(c)
        if c < cutoff**3:
            if r*r == c:
                # No third prime factor is possible, even counted with repetitions.
                result.append((r,2))
                break
            if y*c*c > LIMIT:
                return None
        elif r*r != c and y*c*cutoff > LIMIT:
            return None
    else:
        raise AssertionError("insufficient cutoff, no claim for these parameters")
    assert prod(p**e for p,e in result) == n
    return tuple(result)


@lru_cache(None)
def rows(p):
    table = []
    y = p*p
    while y <= POWER:
        b = (y*p-1)//(p-1)
        table.append((y,b,factors(b,y)))
        y *= p*p
    return table


def solve(D, policy=None, budget=None):
    """Return visited states and sorted leaves, or None for unfinished leaves."""
    assert 1 < D < DCAP and D % 2
    maximum = 2*D-1
    rowbound = isqrt(maximum*LIMIT)
    answers = []
    count = 0

    class Spent(Exception):
        pass

    def visit(X,S,E,external,pending,space):
        nonlocal count
        if count == budget:
            raise Spent
        count += 1
        if not pending:
            if not any(space.values()):
                assert S*D == E*X and gcd(E,D*X) == 1 and D < E < 2*D
                answers.append((X,E,D))
            return
        allowance = maximum//E
        room = LIMIT//X
        forced = 1
        must = []
        # Treat each undecided prime exactly once. A forced prime must enter Y.
        for p,v in pending.items():
            if D % p == 0 or p**v > allowance:
                must.append(p)
                least = p**(v+v%2)
                forced *= least
                if least > rowbound or forced > room:
                    return
        choices = must or list(pending)
        if policy is None or len(choices) == 1:
            q = max(choices)
        else:
            q = policy(choices,pending,space,room//forced,rowbound,bool(must))
            assert q in choices
        rest = pending.copy()
        v = rest.pop(q)
        if not must:
            visit(X,S,E*q**v,external|{q},rest,space)
        bound = min(rowbound,(room//forced)*q**(v+v%2) if must else room)
        if q**(v+v%2) > bound:
            return
        for j,(y,b,terms) in enumerate(rows(q),1):
            if y > bound:
                break
            if 2*j < v or terms is None:
                continue
            Xnext = X*y
            Snext = S*b
            if Snext >= 2*Xnext:
                break
            Enew = E
            need = rest.copy()
            capacity = space.copy()
            capacity[q] = 2*j-v
            for p,m in terms:
                if p in capacity:
                    if capacity[p] < m:
                        break
                    capacity[p] -= m
                elif p in external:
                    Enew *= p**m
                    if Enew > maximum:
                        break
                else:
                    need[p] = need.get(p,0)+m
            else:
                visit(Xnext,Snext,Enew,external,need,capacity)
    try:
        visit(1,1,1,set(),dict(factors(D)),{})
    except Spent:
        return count,None
    return count,tuple(sorted(answers))


if __name__ == "__main__":
    runs = [solve(d) for d in range(3,DCAP,2)]
    valid = sorted(w for n,seq in runs for w in seq)
    print(sum(n for n,seq in runs),len(valid),valid,rows.cache_info())
