"""FM50. Exact finite tests, Python 3.9+, no dependencies."""
from collections import Counter
from math import isqrt, lcm
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions.")


def sieve(X):
    a = bytearray(b'\x01') * (X+1)
    a[:2] = bytes(2)
    for p in range(2, isqrt(X)+1):
        if a[p]:
            a[p*p::p] = bytes((X-p*p)//p+1)
    return a


@lru_cache(None)
def factor(n):
    assert n > 0
    ans = {}
    j = 2
    while j*j <= n:
        while n % j == 0:
            n //= j
            ans[j] = ans.get(j, 0)+1
        j += 1 if j == 2 else 2
    if n > 1:
        ans[n] = 1
    return ans


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d*p**i for i in range(e+1) for d in ds]
    return sorted(ds)


def order(a, p):
    # p known prime and p does not divide a
    n = p-1
    assert a % p
    for f in factor(p-1):
        while n % f == 0 and pow(a, n//f, p) == 1:
            n //= f
    return n


def odd_part(n):
    return n//(n & -n)


def second_branch(X):
    primes = sieve(X)
    n = m = 0
    for Q in range(9, X+1, 8):
        if not primes[Q]:
            continue
        n += 1
        if pow(2, odd_part(Q-1), Q) != 1:
            continue
        m += 1
        f = (pow(2, Q-1, Q*Q)-1)//Q
        # Even use the larger interval with upper endpoint bit_length(Q).
        assert Q-f > Q.bit_length(), (Q, f)
    print('alpha > 1 through', X, 'class 1 mod 8:', n,
          'odd order:', m, 'short residue hits: 0')


def supplies(x, n, q):
    return n % q == 0 if x % q == 1 else pow(x, n, q) == 1


def forced(x, n, candidates):
    # A one-sided search. All displayed witnesses are checked from scratch.
    for q in candidates:
        if supplies(x, n, q):
            yield q


def return_length(x, q):
    # If q returns to x, its length is a multiple of this integer.
    return x if q % x == 1 else order(q, x)


def possible_exception(y, q, d):
    # ord_y(q) is even. The 2-part must vanish on every layer
    # other than d, and be exactly 2 there.
    e = order(y, q)
    b = order(q, y)
    h = b // odd_part(b)
    assert h >= 2 and d % e == 0
    power, j = 1, 0
    while (d//e) % (power*q) == 0:
        power *= q
        j += 1
    if e*power != d or j > 1:
        return False
    if e > 1:
        # Exact initial valuation modulo successive powers of q.
        v, mod = 1, q*q
        while pow(y, e, mod) == 1:
            v += 1
            mod *= q
        if j == 0:
            return v % h == h//2
        if v % h:
            return False
    return j == 1 and h == 2


def test_row(Q, y, d, witnesses):
    if pow(y, d, Q*Q) == 1:
        return 'double return'
    special = set()
    required = {y: d}
    frontier = {y}
    candidates = sorted(set(witnesses) | {Q, y} | set(factor(d)))
    for _ in range(4):
        next_set = set()
        for x in sorted(frontier):
            n = required[x]
            for q in forced(x, n, candidates):
                if q == Q:
                    if x != y:
                        return 'Euler overpayment'
                    continue
                b = return_length(x, q)
                if b % 2 == 0:
                    if x != y:
                        return 'later even order'
                    if not possible_exception(y, q, d):
                        return 'wrong layer or order'
                    special.add(q)
                    if len(special) > 1:
                        return 'two exceptions'
                    continue
                # At x=y the only unreturned target has even order.
                # Elsewhere all links must return. Merge at the same q.
                before = required.get(q, 1)
                after = lcm(before, b)
                if after != before:
                    required[q] = after
                    if after.bit_length() < 90:
                        next_set.add(q)
        frontier = next_set
    return 'open'


def first_branch(X):
    pool = sieve(20000)
    extra = [7639277, 6886519, 12312647, 5318743, 21247, 46436123, 250107389249, 1860194971, 32869133009,
             1223055131, 28583976779, 171465684067]
    assert all(factor(p) == {p: 1} for p in extra)
    witnesses = [p for p in range(3, len(pool)) if pool[p]] + extra
    primes = sieve(X)
    counts = Counter()
    open_cases = []
    for Q in range(9, X+1, 8):
        if not primes[Q]:
            continue
        fs = factor((Q+1)//2)
        if len(fs) != 1:
            continue
        y, s = next(iter(fs.items()))
        d = order(y, Q)
        if d % 2 == 0:
            continue
        assert y % 4 == 1 and d > 1 and pow(2, d, Q) == 1
        status = test_row(Q, y, d, witnesses)
        counts[status] += 1
        if status == 'open':
            open_cases.append((Q, y, s, d))
    print('alpha = 1 through', X, 'initial:', sum(counts.values()),
          'results:', sorted(counts.items()))
    print('unresolved (Q,y,s,d):', open_cases)
    assert [Q for Q, _, _, _ in open_cases] == [
        6361, 271177, 287257, 318841, 679033, 747673, 949513, 978217]
    assert all(s == 1 and primes[d] for Q, y, s, d in open_cases)


def mul(z, w, q):
    a, b = z
    c, d = w
    return ((a*c-b*d) % q, (a*d+b*c) % q)


def gaussian_power(z, e, q):
    w = (1, 0)
    while e:
        if e % 2:
            w = mul(w, z, q)
        z = mul(z, z, q)
        e //= 2
    return w


def quartic(a, b, q, p8):
    # Output 1, -1 or 0 (the latter if the symbol is +/-i).
    if q % 4 == 3:
        u, v = gaussian_power((a, b), (q*q-1)//4, q)
        if v:
            return 0
        assert u in (1, q-1)
        return (1 if u == 1 else -1) * (1 if p8 == 1 else -1)
    j = sqrt_minus_one(q)
    t, u = (a+b*j) % q, (a-b*j) % q
    z = pow(t * pow(u, -1, q), (q-1)//4, q)
    return 1 if z == 1 else (-1 if z == q-1 else 0)


@lru_cache(None)
def sqrt_minus_one(q):
    return next(i for i in range(q) if (i*i+1) % q == 0)


def quartic_checks():
    primes = sieve(5000)
    qs = [q for q in range(3, 100) if primes[q]]
    fibers = pairs = 0
    for q in qs:
        for p8 in (1, 5):
            counts = Counter()
            for a in range(q):
                for b in range(q):
                    m = (a*a + b*b) % q
                    if m and pow(m, (q-1)//2, q) == 1:
                        sign = quartic(a, b, q, p8)
                        assert sign
                        counts[m, sign] += 1
            for m in {t*t % q for t in range(1, q)}:
                for sign in (-1, 1):
                    assert counts[m, sign] == (q - (1 if q % 4 == 1 else -1))//2
                fibers += 1
    for a in range(-71, 72, 2):
        for b in range(0, 72, 2):
            p = a*a+b*b
            if p > 5000 or not primes[p] or (a-b) % 4 != 1:
                continue
            for q in qs:
                if q == p:
                    continue
                actual = pow(q, (p-1)//4, p)
                assert quartic(a, b, q, p % 8) == (
                    1 if actual == 1 else (-1 if actual == p-1 else 0))
                pairs += 1
    print('square norm fibers:', fibers, 'quartic sign comparisons:', pairs)


def layer_checks():
    # Compare the valuation shortcut with independently evaluated factors.
    prime = sieve(300)
    ps = [p for p in range(3, 300) if prime[p]]
    tests = 0
    for y in ps[:20]:
        layers = {1: y-1}
        for d in range(3, 70, 2):
            ds = divisors(d)
            value = y**d-1
            for m in ds[:-1]:
                value, rem = divmod(value, layers[m])
                assert rem == 0
            layers[d] = value
            for q in ps:
                if (q == y or pow(q, odd_part(y-1), y) == 1
                        or pow(y, d, q) != 1 or (y % q == 1 and d % q)):
                    continue
                ok = True
                for m in ds[1:]:
                    c = layers[m]
                    power = 1
                    while c % q == 0:
                        c //= q
                        power *= q
                    expected = y-1 if m == d else 1
                    ok &= pow(power, odd_part(y-1), y) == expected
                assert possible_exception(y, q, d) == ok
                tests += 1
    print('exact factor vs index tests:', tests)


def joint():
    Q, y, u, d = 184153, 92077, 250107389249, 7673
    assert all(factor(x) == {x: 1} for x in [Q, y, u, d])
    assert Q+1 == 2*y
    assert [order(a, b) for a, b in [(y, Q), (y, u), (u, y), (u, Q)]] == [d]*4
    assert order(d, u) == 62526847312
    assert supplies(y, d, Q) and supplies(y, d, u)
    assert supplies(u, d, y) and supplies(u, d, Q)
    assert y % d == u % d == 1
    print('184153: two distinct suppliers for capacity one')
    C, rem = divmod((3181**53-1)//3180, 53*6361)
    assert rem == 0 and C % 53 and C % 6361
    assert C % 3181 == 60 and order(60, 3181) == 795
    assert order(53, 3181) == 1590 and order(53, 107) == 53
    assert factor(791291) == {791291: 1}
    assert order(107, 791291) == 53 and order(791291, 107) == 106
    print('6361: return to 53 required and length at 53 prime to 53')
    # Verify a case with s > 1 stops only after forcing another row.
    assert 337 == 2*13**2-1 and order(13, 337) == 21
    assert order(13, 61) == order(61, 13) == 3
    assert supplies(61, 3, 97) and order(97, 61) == 30


if __name__ == '__main__':
    joint()
    layer_checks()
    quartic_checks()
    first_branch(10**6)
    second_branch(10**8)
    print('Finite checks passed. No general proof is machine certified.')
