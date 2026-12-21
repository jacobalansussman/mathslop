"""Companion to Odd-perfect-Gemini-followup.md. Run python3 -B verify_gemini_followup.py.
Python 3.9+, standard library. No network, input files or probabilistic tests.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O and without PYTHONOPTIMIZE")

def B(p):
    return p*p+p+1

def I(p, a):
    return F(p**(a+1)-1, p**a*(p-1))

@lru_cache(None)
def certified(n):
    # False may mean we elected to ignore a large residual cofactor.
    if n == 2:
        return True
    return (3 <= n <= 5*10**12 and n % 2 == 1
            and all(n % d for d in range(3, isqrt(n)+1, 2)))

PRIMES = tuple(p for p in range(2, 10001) if certified(p))
assert len(PRIMES) == 1229

@lru_cache(None)
def factors(n):
    """A certified subfactorization. The cached counters are never modified."""
    assert n > 0
    original = n
    ans = Counter()
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            ans[p] += 1
            n //= p
    if n % 147739 == 0:  # a helpful factor of B(990151)
        ans[147739] += 1
        n //= 147739
    if certified(n):
        ans[n] += 1
    assert all(certified(p) for p in ans)
    assert original % prod(p**a for p, a in ans.items()) == 0
    return ans

def denominator_regression():
    counts = Counter()
    for r in range(1, 20001, 2):
        primes = factors(r)
        assert prod(p**a for p, a in primes.items()) == r
        if any(a != 1 for a in primes.values()):
            continue
        m = r*r
        sigma = prod(B(p) for p in primes)
        if sigma >= 2*m:
            continue
        common = gcd(m, sigma)
        D, U = m//common, sigma//common
        if U % 3:
            assert sigma % 27
        if sigma % 27 == 0:
            continue
        fully = {p for p in primes if sigma % (p*p) == 0}
        c = 3 if 3 in fully else 1
        A = prod(set(primes)-fully)
        free = fully - {3}
        assert len(free) <= 2 and D % A == 0
        assert r == c*A*prod(free)
        if free:
            P = max(free)
            outside = prod(B(p) for p in set(primes)-free)
            assert outside % P == 0 and outside < 2*(c*A)**2
        if len(free) == 2:
            assert D == A*A and r <= 972*A**5
        assert r <= 972*D**3
        counts[len(free)] += 1
    r = 3*7*13*107*191
    sigma = prod(B(p) for p in factors(r))
    assert F(sigma,r*r) == F(771144127,417670969) < 2
    assert gcd(771144127,3) == 1 and (107*191)**2 == 417670969
    assert {p for p in factors(r) if sigma % (p*p) == 0} == {3,7,13}
    print("Two fully cancelled non-3 primes in explicit example, root", r)
    print("Denominator regression through 20000, by number of fully cancelled non-3 primes",dict(counts))

def check_square():
    def path(*nodes):
        assert all(certified(p) for p in nodes)
        assert all(B(p) % q == 0 for p, q in zip(nodes, nodes[1:]))
        return nodes
    left = path(7, 19, 127, 5419, 31, 331, 7)
    right = path(5419, 1009, 9181, 7)
    assert all(p > 48 or p % 4 == 3 for p in left+right)
    assert B(9181) % 49 == 0 and B(331) % 7 == 0
    line = path(13, 61, 97, 3169, 3348577, 3737657091169, 181, 79, 7)
    assert [p for p in line[1:] if p < 169 and p % 4 == 1] == [61, 97]
    routes = {
        7: (7,), 11: path(11,7), 19: left[1:], 31: left[4:],
        37: path(37,7), 53: path(53,7),
        17: path(17,307,733,19,127,5419,31,331,7)
    }
    for t, expected, end in [(61,[31,33,35,37],4563), (97,[49,51,53,55,57],7137)]:
        assert t**5 >= 169
        low = I(3,4)*I(13,2)*(I(61,2) if t == 97 else 1)
        top = t/low
        assert top == F(end,121)
        ds = [d for d in range(1,t,2) if t < 2*d and d <= top]
        assert ds == expected
        for d in ds:
            assert (any(d % p == 0 and p*p <= t for p in PRIMES if p != 3)
                    or any(d % p == 0 and t not in route and route[-1] == 7
                           for p, route in routes.items()))
        print("I.3   X =",t,"D =",ds,"all excluded")
    print("I.3   chains for 7 and 13 checked")

def roles(j, s, denominator, seed=None):
    """Possible exceptional bases, 0 for an exceptional base not yet encountered.
    denominator = 1 means its contributions have been omitted.
    seed is forced to be an ordinary base when present.
    """
    X = 3**j
    out = set()
    def visit(count, ordinary, q):
        if count[3] > j or any(count[p] > 2 for p in ordinary):
            return
        pending = set(count) - ordinary - {3, s, q}
        if not pending:
            out.add(q)
            return
        p = min(pending)
        if p*p > X and count[p] <= 2:
            visit(count + factors(B(p)), ordinary | {p}, q)
        if q == 0 and p >= 13 and p % 4 == 1:
            visit(count + factors((p+1)//2), ordinary, p)

    if seed is None:
        visit(factors(denominator), set(), 0)
    else:
        assert seed*seed > X and seed != s and certified(seed)
        visit(factors(denominator) + factors(B(seed)), {seed}, 0)
    return out

def tail(j, T):
    y = F(2,5)
    return F(3*j+54,T) + F(T+2,T)*y**10*(11-10*y)/(1-y)**2

def check_mixed():
    T = 5000
    assert T <= PRIMES[-1]
    assert pow(5,3,7)==6 and pow(5,2,13)==12
    assert all(sum(s**k for k in range(b+1)) % 5 for s in [7,13] for b in [0,2])
    large = F(7,6)*F(13,12)/(1-tail(14,3**7))*F(3,4)
    assert tail(14,3**7) < 1 and large < 1
    rows = tests = seeds = 0
    maxratio = F(0)
    for j in (2,4,6,8,10,12):
        X = 3**j
        assert tail(j,T) < 1
        for s in (7,13):
            use_D = s == 7 and j in (2,4,6)
            ds = [d for d in range(X+1, (3*X+1)//2) if d % 2 and d % 3] if use_D else [1]
            for d in ds:
                tests += 1
                qs = roles(j,s,d)
                if not qs:
                    continue
                rows += 1
                allowed = []
                for p in PRIMES:
                    if p > T:
                        break
                    if p*p <= X or p == s:
                        continue
                    seeds += 1
                    if roles(j,s,d,p):
                        allowed.append(p)
                def ratio(q):
                    lower_q = q or (17 if s == 13 else 13)
                    small = prod(I(p,2) for p in allowed if p != q)
                    upper = F(s,s-1)*F(lower_q,lower_q-1)*small/(1-tail(j,T))
                    threshold = F(2*X,d) if use_D else F(4,3)
                    return upper/threshold
                worst = max(ratio(q) for q in qs)
                assert worst < 1, (j,s,d,qs,worst)
                maxratio = max(maxratio, worst)
                print("II    j=%2d s=%2d D=%3s q=%s bases=%2d ratio=%.9f"
                      % (j,s,str(d) if use_D else "-",sorted(qs),len(allowed),float(worst)))
    assert maxratio < F(999,1000)
    print("II   ",tests,"initial tests,",rows,"remaining rows,",seeds,"seed tests")
    print("II    worst ratio %.9f, j >= 14 ratio at most %.9f" % (float(maxratio),float(large)))

def check_transfer():
    # Polynomial identities by evaluation on grids larger than each degree.
    # The degree in r of the factorization difference is at most eight.
    for r in range(9):
        assert sum(r**a for a in range(9)) == B(r)*B(r**3)
    for h in range(6):
        for d in range(2):
            L = 1+d
            T1 = h**3+2*h*h+3*h+4
            T2 = h**3+3*h*h+6*h+10
            H = h*h+3*h+6
            assert T2-T1 == H
            R = L*h**4+h**3+h*h+h+1
            c1 = -4*L*h**4-3*h**3-2*h*h-h
            c2 = 6*L*h**4+3*h**3+h*h
            assert c1+4*R == T1 and c2+4*c1+10*R == T2
            for ell in range(3):
                rem = 21*h**3+(3*ell+46)*h**2+(8*ell+66)*h+ell**2+15*ell+60
                assert ell*R-(ell+T2)*(ell+H) == h**4*(L*ell-h-6)-rem
    assert F(5,2000**2)+F(10,2000)<F(1,100)
    assert 21+F(3,100)+F(46,100)+F(8,10000)+F(66,10000)+F(1,10**6)+F(15,10**6)+F(60,10**6)<26
    delta = F(1,1001)
    g = (8-100*delta)*F(2,19)
    assert g == F(15816,19019) and 1/(3+g/4) == F(19019,61011) < F(99,317) < F(5,16)
    assert 6-4-14*delta > 6*g/4 and 1-2*delta > g/4
    assert F(3,7)>g/2 and F(6,7)-10*delta>g
    assert min(F(9,10), F(5,7)+F(1,6), F(5,6), F(3,5)+F(1,4), F(3,5)+F(4,17))>g
    assert F(3,5)+F(4,17)==F(71,85)
    for v in (10,12):
        slack = v-2+g/2-v*(g+10*delta)
        assert slack >= 0 and (slack==0)==(v==10)
    print("Transfer identities and rational comparisons checked. Conditional exponent",1/(3+g/4))

if __name__ == "__main__":
    denominator_regression()
    check_square()
    check_mixed()
    check_transfer()
