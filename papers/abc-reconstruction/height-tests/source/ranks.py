"""Symmetric rank checks for 'What the height can see'. Standard library only.
Integer counts and rational identities are exact. The two-scale estimates are
floating-point diagnostics and are not used by any assertion.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import sqrt, pi, log, comb
from functools import lru_cache
import json


def shift(i, ds):
    return ds[min(i, len(ds)-1)]


def cost(a, p, ds):
    out = i = 0
    while a:
        a, x = divmod(a, p)
        out += x * p**(i + shift(i, ds))
        i += 1
    return out


def missing(p, ds):
    e = {i+d for i, d in enumerate(ds)}
    return sorted(set(range(max(e)+1))-e)


def coefficients(p, ds):
    # Use the full progression list, independently of the missing positions.
    J = len(ds)-1
    c, L = p**ds[-1], p**J
    period = L*c
    reps = [cost(r, p, ds) for r in range(1, L)] + [period]
    assert reps == sorted(set(reps))
    assert all(cost(r+L, p, ds) == cost(r, p, ds)+period for r in range(L))
    delta = sum(F(1, 2)-F(t, period) for t in reps)
    return F(L, period), delta/2-F(1, 4)


def decode(p, density, beta):
    c = 1/density
    assert c.denominator == 1
    M = (4*c*(beta+F(1, 2)) + c-1)/(p-1)
    assert M.denominator == 1 and M >= 0
    omitted, e, n = [], 0, int(M)
    while n:
        n, d = divmod(n, p)
        assert d in (0, 1)
        if d:
            omitted.append(e)
        e += 1
    assert c == p**len(omitted)
    return omitted


def invert():
    count = 0
    for p, depth in [(2, 9), (3, 6), (5, 4), (7, 3)]:
        seen = set()
        for J in range(depth+1):
            for tail in combinations_with_replacement(range(5), J):
                ds = (0,)+tail
                if J and ds[-2] == ds[-1]:
                    continue  # canonical onset of final plateau
                pair = coefficients(p, ds)
                assert pair not in seen
                seen.add(pair)
                miss = decode(p, *pair)
                assert miss == missing(p, ds)
                allowed = [e for e in range(J+ds[-1]+9) if e not in miss]
                assert all(e-i == shift(i, ds) for i, e in enumerate(allowed))
                count += 1
    return count


def symmetric_series(n, p, ds):
    # Start with the slack factor 1/(1-z).
    rank = [1]*(n+1)
    for a in range(1, n+1):
        w = cost(a, p, ds)
        if w > n:
            break
        for m in range(w, n+1):
            rank[m] += rank[m-w]
    return rank


def recurrence(n, p, ds):
    # Independent allowed-parts description by base-p digits. Use q F'/F.
    allowed = [k for k in range(1, n+1)
               if all((k//(p**e)) % p == 0 for e in missing(p, ds))]
    b = [0]+[1]*n
    for a in allowed:
        for k in range(a, n+1, a):
            b[k] += a
    h = [1]
    for m in range(1, n+1):
        a, rem = divmod(sum(h[m-k]*b[k] for k in range(1, m+1)), m)
        assert not rem
        h.append(a)
    return h


def examples():
    rows = []
    for p, ds in [(2, (0,)), (2, (0,1)), (2, (0,0,1)), (2, (0,0,0,1)),
                  (2, (0,2)), (2, (0,1,2)), (3, (0,1)), (5, (0,1))]:
        h = symmetric_series(8192, p, ds)
        assert h[:257] == recurrence(256, p, ds)
        rho, b = coefficients(p, ds)
        assert decode(p, rho, b) == missing(p, ds)
        # Cancel the unknown multiplicative constant by taking a ratio.
        def estimate(m):
            a = pi*sqrt(2*float(rho)/3)
            return round((log(h[4*m])-log(h[m])-a*sqrt(m))/log(4), 6)
        rows.append(dict(p=p, offsets=ds, missing=missing(p, ds),
                         density=str(rho), log_coefficient=str(b),
                         ranks={m:h[m] for m in (64,256,2048,8192)},
                         beta_estimate={m:estimate(m) for m in (128,512,2048)}))
    return rows


def tensors():
    rows = []
    for m in range(1, 11):
        # Enumerate S_m orbits as partitions, with zeros implicit.
        def partitions(budget, smallest=1):
            yield ()
            for a in range(smallest, budget+1):
                for tail in partitions(budget-a, a):
                    yield (a,)+tail
        orbits = list(partitions(m))
        for p, ds in [(2, (0,)), (2, (0,1)), (2, (0,0,1)), (3, (0,1))]:
            w = [cost(a, p, ds) for a in range(m+1)]
            passing = [t for t in orbits if sum(w[a] for a in t) <= m]
            assert len(passing) == symmetric_series(m, p, ds)[m]
            def multiplicity(t):
                choices, rem = 1, m
                for a in sorted(set(t)):
                    k = t.count(a)
                    choices *= comb(rem, k)
                    rem -= k
                return choices
            ordered = sum(map(multiplicity, passing))
            @lru_cache(None)
            def words(k, budget):
                if k == 0:
                    return 1
                return sum(words(k-1, budget-y) for y in w if y <= budget)
            assert ordered == words(m, m)
            if ds == (0,):
                assert ordered == comb(2*m, m)
            if m in (4, 8, 10):
                rows.append(dict(m=m, p=p, offsets=ds, ordered=ordered,
                                 symmetric=len(passing)))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(json.dumps(dict(profiles=invert(), examples=examples(), tensor_checks=tensors()),
                     indent=2))
