"""Certificate replay for ASN1. Python 3.11+, SymPy 1.14. No network or data files.

The infinite tail, the role counts and the proof of coverage are in the note.
Run without -O. A missed factor only weakens forward propagation. The reverse
test below recomputes valuations from the complete underlying divisor sums.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
from sympy import factorint, isprime

if not __debug__:
    raise RuntimeError("Run this checker with assertions enabled.")


def sieve(n):
    marks = [True] * (n + 1)
    for i in range(2, n + 1):
        if marks[i]:
            yield i
            for j in range(i * i, n + 1, i):
                marks[j] = False


PRIMES = tuple(p for p in sieve(35000) if p > 2)
TRIAL = PRIMES[:900]
LIMIT = 8000


def complete(n):
    """Exact input factors and optional small cofactors, all primes < 2^64."""
    assert 0 < n < 2**64
    f = Counter({int(p): int(v) for p, v in factorint(n).items()})
    assert prod(p**v for p, v in f.items()) == n
    assert all(2 <= p < 2**64 and v > 0 and isprime(p) for p, v in f.items())
    return f


@lru_cache(maxsize=30000)
def incoming(n):
    """Factor an odd divisor of n. Ignore large unverified residues."""
    assert n > 0 and n % 2
    out = Counter()
    for p in TRIAL:
        if p*p > n:
            break
        while n % p == 0:
            out[p] += 1
            n //= p
    if 1 < n < 2**64 and isprime(n):
        out[n] += 1
    elif 1 < n < 10**18:
        out.update(complete(n))
    return out


def sigma(p, a):
    return (p**(a+1) - 1) // (p-1)


def val(n, p):
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def prefix(seq, length):
    out = [F(1)]
    for p in seq:
        if len(out) > length:
            break
        out.append(out[-1] * F(p, p-1))
    assert len(out) == length+1
    return out


def run(e, slots):
    # Regular exponents are 2 or e, with at most 'slots' copies of e.
    assert (e, slots) in ((4, 2), (6, 1), (8, 1))
    totals = Counter()
    fermat_budget = slots if e == 4 else 0

    def reject(tag):
        totals['leaves'] += 1
        totals[tag] += 1

    for L in range(3, 13**4 if e == 8 else LIMIT, 2):
        A = L*L
        af = complete(A)
        K = af[3] + (e if 3**e > A else 0)
        J = 2*K + sum(v for p, v in af.items() if p % 3 == 1) + slots*e + 1
        greater = PRIMES[bisect_right(PRIMES, L):]
        high = prefix((p for p in PRIMES if p**e > A), slots)
        one = prefix((p for p in greater if p % 3 == 1), K)
        two = prefix((p for p in greater if p % 3 == 2), J)
        reg = high[slots] * one[K] * two[J]
        if reg * F(5, 4) <= F(4, 3):
            continue
        # h=(Q+1)/2 divides the odd Euler divisor sum. A prime in h
        # that cannot be regular must divide A. It cannot equal Q.
        q0 = next(q for q in PRIMES if q % 4 == 1 and
                  all(p**e > A or af[p] for p in complete((q+1)//2)))
        cases = [(1, F(max(q0, 13), max(q0, 13)-1))]
        if q0 == 5 and not af[5]:
            # Q=5, alpha=1 or alpha>=5. The lower bound for v5(D)
            # follows from alpha <= v5(D) + fermat_budget.
            cases += [(5**max(0, a-fermat_budget), u)
                      for a, u in ((1, F(6, 5)), (5, F(5, 4)))]
        ds = set()
        for divisor, upper in cases:
            cap = reg * upper
            if e == 8:
                # A preliminary filter for the single eighth power. Test
                # factors of sigma(p^8) only below L+1. If p is absent,
                # the upper bound remains valid. Return to the looser
                # bound reg after picking D, since the filter forgot Q.
                five = upper > F(13, 12)
                qfloor = 5 if five else max(q0, 13)
                lower = PRIMES[40]
                for p in PRIMES[:40]:
                    if p**8 <= A or (five and p % 3 == 2):
                        continue
                    forced_small = [r for r, a in incoming(sigma(p, 8)).items()
                                    if r <= L and a > af[r]]
                    if forced_small and (five or len(forced_small) > 1
                                         or forced_small[0] % 4 != 1
                                         or forced_small[0] < qfloor):
                        continue
                    lower = p
                    break
                cap = upper * F(lower, lower-1) * one[K] * two[0 if five else J]
            if cap <= F(4, 3):
                continue
            bottom = max(A+1, int(2*A/cap))
            for j0 in range((bottom//divisor) | 1, 3*A//(2*divisor)+1, 2):
                d0 = divisor*j0
                if d0 > A and 2*A <= d0*cap and gcd(d0, L) == 1:
                    ds.add(d0)
        if ds:
            totals['roots'] += 1
            totals['max_L'] = L

        def visit(u, assigned, q, h, k, j, goal, least):
            # u is a lower bound on the input valuations, including D.
            # assigned[q]=0 means Q is known and alpha remains unresolved.
            # goal includes I(Q^alpha) in this case.
            totals['nodes'] += 1
            if goal < 1:
                return reject('above')
            forced = []
            for p, z in u.items():
                need = z-af[p]
                if need <= 0:
                    continue
                if p in assigned:
                    if assigned[p] and need > assigned[p]:
                        return reject('overdrawn')
                    continue
                sq = p > L and need <= 2 and (k if p % 3 == 1 else j) > 0
                big = h > 0 and need <= e and p**e > A
                eu = not q and p % 4 == 1 and p >= q0
                if p < least or not (sq or big or eu):
                    return reject('no_role')
                forced.append((sq+big+eu, p, sq, big, eu))
            if not q:
                lo = max(q0, least)
                y = F(lo, lo-1)
                if lo == 5 and df[5] + fermat_budget < 5:
                    y = F(6, 5)
            elif not assigned[q]:
                y = F(q, q-1)
                if goal < F(q+1, q):
                    return reject('Euler_min')
            else:
                y = F(1)
            left3 = af[3] + assigned.get(3, e if h and 3**e > A else 0) - u[3]
            if left3 < 0:
                return reject('three')
            k = min(k, left3)
            room = high[h]*one[k]*two[j]
            if y*room < goal:
                return reject('below')

            def place(p, sq, big, eu, new_least):
                if sq and (k if p % 3 == 1 else j):
                    t = sigma(p, 2)
                    visit(u+incoming(t), {**assigned, p: 2}, q, h,
                          k-(p % 3 == 1), j-(p % 3 == 2), goal*F(p*p, t), new_least)
                if eu:
                    if ((p-1) & (p-2)) == 0:
                        for a in range(1, df[p]+fermat_budget+1, 4):
                            if a >= u[p]-af[p]:
                                t = sigma(p, a)
                                visit(u+incoming(t//2), {**assigned, p: a}, p, h,
                                      k, j, goal*F(p**a, t), new_least)
                    else:
                        visit(u+incoming((p+1)//2), {**assigned, p: 0}, p, h,
                              k, j, goal, new_least)
                if big:
                    t = sigma(p, e)
                    visit(u+incoming(t), {**assigned, p: e}, q, h-1, k, j,
                          goal*F(p**e, t), new_least)

            if forced:
                _, p, sq, big, eu = min(forced)
                before = totals['nodes']
                place(p, sq, big, eu, least)
                if before == totals['nodes']:
                    return reject('tightened')
                return
            # With only quadratic rows left, targets 2 mod 3 are frozen.
            if not h and q and assigned[q]:
                for p, a in assigned.items():
                    if p % 3 == 2:
                        have = df[p] + sum(val(sigma(r, b), p) for r, b in assigned.items())
                        if have != a+af[p]:
                            return reject('frozen')
            # The least unassigned prime, if needed, has a rational bound.
            gap = goal/y if q else goal
            n = h+k+j+int(not q)
            assert gap > 1, ('unresolved interval', L, D, assigned, gap)
            z = n*gap/(gap-1)
            assert z < PRIMES[-1], ('extend sieve', L, D, z)
            totals['fallback'] += 1
            totals['max_floor_z'] = max(totals['max_floor_z'], int(z))
            before = totals['nodes']
            for p in PRIMES:
                if p > z or (not q and F(p, p-1)*room < goal):
                    break
                if p < least or p in assigned:
                    continue
                place(p, p > L, h and p**e > A, not q and p % 4 == 1 and p >= q0, p+2)
            if before == totals['nodes']:
                return reject('no_small_prime')

        for D in sorted(ds):
            assert A < D and 2*D < 3*A and gcd(D, 2*A) == 1
            df = complete(D)
            totals['denominators'] += 1
            visit(df, {}, 0, slots, K, J, F(2*A, D), 3)
    print('e =', e, 'slots =', slots, dict(sorted(totals.items())), flush=True)


def extra_check():
    # External prime-power deletion with base >= 5, 81 <= L < 1000.
    def partitions(n, start=4):
        yield ()
        for i in range(start, n+1, 2):
            for tail in partitions(n-i, i):
                yield (i,) + tail

    tested = 0
    largest = (F(0), 0, ())
    for L in range(81, 1000, 2):
        f = complete(L)
        if len(f) != 1 or f[3]:
            continue
        for exps in partitions(12):
            E = sum(exps)
            if E < 8 or 3**E > L*L:
                continue
            row_count = E + 2*sum(f.values()) + 1
            upper = F(13, 12)
            for e in exps:
                p = next(p for p in PRIMES if p**e > L*L)
                upper *= F(p, p-1)
            upper *= prefix((p for p in PRIMES if p>L and p % 3 == 2), row_count)[-1]
            assert upper < F(8, 5)
            tested += 1
            largest = max(largest, (upper, L, exps))
    u, L0, e0 = largest
    print('External prime-power inequalities:', tested,
          'largest upper bound <', str(int(u*10000)+1)+'/10000', 'at', L0, e0)
    assert 5**15 < 3**22
    assert F(22,75) + F(27,1000) < 1-F(13,12)/F(8,5)
    assert 13**3 < 3**8
    assert 3*39**3 * 10 < 7*(2**18)
    assert 48*8*7**8 < 2**8*10**8


if __name__ == '__main__':
    assert F(5, 4)*F(21, 20)*F(8000, 8000-63) < F(4, 3)
    assert F(89, 88)**2 < F(21, 20)
    assert 13**6 * 5**5 > 102**5 and 13**4 < 3**10
    assert F(1, 17) + F(1, 13**6) + F(80, 13**4) < F(1, 16)
    assert 1333*9 < 1500*8
    extra_check()
    run(4, 2)
    run(6, 1)
    run(8, 1)
    print('All branches closed.')
