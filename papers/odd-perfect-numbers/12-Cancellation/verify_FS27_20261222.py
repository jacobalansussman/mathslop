"""FS27. Finite tests of auxiliary claims only, Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, isqrt
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions.")


def v(x, p=2):
    assert x > 0
    a = 0
    while x % p == 0:
        x //= p
        a += 1
    return a


def G(x, n):
    return (x**n - 1) // (x - 1)


@lru_cache(None)
def factor(x):
    c = Counter()
    i = 2
    while i*i <= x:
        while x % i == 0:
            x //= i
            c[i] += 1
        i += 1 if i == 2 else 2
    if x > 1:
        c[x] += 1
    return c


def fermat(p):
    return ((p-1) & (p-2)) == 0


@lru_cache(None)
def row(p, a):
    n = a + 1
    sig = G(p, n)
    fac = factor(sig)
    # order exceeds 2 iff the square is not 1
    act = {z for z in fac if z != 2 and p*p % z != 1}
    if a % 2 == 0:
        orders = {next(j for j in range(1, n+1) if pow(p, j, z) == 1)
                  for z in act}
        assert orders == {j for j in range(2, n+1) if n % j == 0}
    assert all(not fermat(z) for z in act)
    return fac, act


def accounts(a):
    S = set(a)
    qlist = [x for x in S if a[x] % 2]
    assert len(qlist) <= 1 and all(x % 4 == a[x] % 4 == 1 for x in qlist)
    q = next(iter(qlist), None)
    reg = S - set(qlist)
    b, hits, i = Counter(), Counter(), Counter()
    c, d, act = {}, {}, {}
    for x in S:
        fac, full = row(x, a[x])
        b.update(fac)
        hits.update(set(fac))
        act[x] = full & S
        c[x] = len(act[x])
        i.update(act[x])
        if x in reg:
            tau = prod(e+1 for e in factor(a[x]+1).values())
            d[x] = max(tau-1, c[x]+bool(full-S))
            assert d[x] <= len(full)
            if d[x] == c[x] == 1:
                z, = act[x]
                L = a[x]+1
                assert list(factor(L).items()) == [(L, 1)]
                assert G(x, L) == z**fac[z]*(L if (x-1) % L == 0 else 1)
    assert all(b[z] == v(prod(G(x, a[x]+1) for x in S), z) for z in S)
    U = {z for z in S if hits[z] <= 1}
    FF = {z for z in S-U if fermat(z)}
    M = S - U - FF
    D, Q = sum(d[x]-1 for x in reg), c.get(q, 0)
    B = sum(1-i[z] for z in U)
    C = sum(b[z]-i[z] for z in M)
    T = sum(b[z] != a[z] for z in S)
    O = sum(d[x]-c[x] for x in reg)
    delta = D+Q+B+C+T
    assert min(D,Q,B,C,T,O) >= 0
    assert delta == len(qlist)+sum(b[z]-1 for z in M)-len(FF)+O+T
    A = sum(b[z]-2 for z in M)
    # No f >= 1+2^64 in this finite test. W counts every member of M.
    assert all(f < 1+2**64 for f in FF)
    assert A + len(M) + len(qlist) <= 2*delta+8
    assert len(FF) <= 8+D+C+O+T
    H = {x for x in reg-FF if a[x] >= 4}
    low = reg-FF-H
    starts = {}
    for group in [H, low]:
        succ = {}
        for x in group:
            if d[x] != 1 or c[x] != 1 or (x-1) % (a[x]+1):
                continue
            z, = act[x]
            if z in group & U and a[z] == b[z]:
                assert G(x, a[x]+1) == (a[x]+1)*z**a[z]
                assert v(z-1)+v(a[z]) < v(x-1)+v(a[x])
                succ[x] = z
        assert len(set(succ.values())) == len(succ)
        starts[frozenset(group)] = group - set(succ.values())
    h, ell = len(starts[frozenset(H)]), len(starts[frozenset(low)])
    assert h <= 3*delta+4 and ell <= 7*delta+13
    assert 2*h+1+2*D+h+1+ell <= 18*delta+27
    return delta, len(FF), len(M), O


def specimens():
    bases = (3,5,7,11,13,17,19,31,59,61,181,313)
    for length in range(5):
        for group in combinations(bases, length):
            for exps in product(*[(2,4,1,5) if p % 4 == 1 else (2,4)
                                   for p in group]):
                if sum(e % 2 for e in exps) <= 1:
                    yield dict(zip(group, exps))


def truncation(a):
    k = len(a)
    P = prod((F(G(p,e+1),p**e) for p,e in a.items()), start=F(1))
    marks = [t for p,e in a.items() for t in (p,p**e)]
    b = 2
    for j in range(2*k+1):
        bp = (2**(k+3))*(k+1)*b**k
        if all(not b < t <= bp for t in marks):
            break
        b = bp
    else:
        raise AssertionError("no empty interval")
    approx, limits, omissions, retained = F(1), 0, 0, 1
    for p,e in a.items():
        if p > bp:
            omissions += 1
        elif p**e > bp:
            assert p <= b
            approx *= F(p,p-1)
            limits += 1
        else:
            assert p**e <= b
            approx *= F(G(p,e+1),p**e)
            retained *= p**e
    assert abs(P-approx) <= F(k*2**k,bp) < F(1,2*b**k)
    assert approx.denominator <= b**k
    if limits:
        assert v(approx.numerator) <= v(approx.denominator)
    if approx == 2:
        assert not limits and retained <= b**k
    else:
        assert abs(P-2) >= F(1,2*b**k)
    return int(bool(limits)), int(bool(omissions)), j


def arithmetic():
    assert (F(14,10)*30**6)**2 * 3**9 < (2*10**11)**2
    assert 2**63 > 2*10**11*(1+5*64)
    assert (G(3,5), G(313,3)) == (11**2, 3*181**2)
    assert [v(G(p,L),181) for p,L in [(313,3),(59,5)]] == [2,1]
    assert accounts({313:2,181:2,59:4})[2] >= 1
    cnt = Counter()
    for a in specimens():
        d, f, r, o = accounts(a)
        cnt.update(dict(total=1, shared_F=bool(f), shared_M=bool(r),
                        outside_charge=bool(o)))
        if a:
            cnt['deficient' if prod(G(p,e+1) for p,e in a.items())
                < 2*prod(p**e for p,e in a.items()) else 'nondeficient'] += 1
        truncation(a)
    print("Euler-shaped samples", dict(sorted(cnt.items())))
    # Exercise escape and multiple intervals far beyond the basic grid.
    mixed = [{3:400, 1009:1}, {3:60,5:1,7:200}, {65537:2},
             {5:81, 7:60}, {3:2, 5:1, 7:2, 11:2, 13:2}]
    sample = list(map(truncation, mixed))
    assert any(x[0] for x in sample) and any(x[1] for x in sample)
    print("truncations (limit, omission, empty interval)", sample)
    # Disjoint extensions on NONPERFECT cores. Dirichlet is not tested.
    ex = 0
    for a in [{3:2},{5:1},{3:2,5:1},{7:2,13:1},{3:4,5:1}]:
        rad = prod(a)
        d = accounts(a)[0]
        for p in range(2*rad-1,3000,2*rad):
            if factor(p) == {p:1} and all(G(x,e+1)%p for x,e in a.items()):
                assert G(p,3)%rad == 1 and accounts({**a,p:2})[0] == d+2
                ex += 1
    assert ex > 0
    print("disjoint square extensions with cost +2", ex)

def descent():
    n = 0
    for L in range(3,102,2):
        for x in range(1+2*L,5000,2*L):
            t = v(x-1)+v(L-1)
            assert 2**t <= (x-1)*(L-1)//L < x
            assert v(G(x,L)//L-1) == t-1
            assert L**5 < 2**(4*(L-1))
            n += 1
    # Rational part of the fifth-power potential at the worst possible t'.
    for t in range(2,10002):
        assert (5*t-4)**5 >= 5**5*t*(t-1)**4
    # Independent Pell enumeration in a small range.
    pell, u, z = set(), 2, 1
    while u <= 40000:
        if u % 2 == 0:
            pell.add(u//2)
        u, z = 2*u+3*z, u+2*z
    assert pell == {y for y in range(1,20001) if (4*y*y-1)%3 == 0
                    and 3*isqrt((4*y*y-1)//3)**2 == 4*y*y-1}
    print("normalized dyadic checks", n, "tangent tests", 10000,
          "Pell y <= 20000", sorted(pell))


def small_R(k):
    assert 0 <= k <= 3
    if k == 0:
        return 1
    b = 2
    for _ in range(2*k):
        b = 2**(k+3)*(k+1)*b**k
    return b**k


def cutoff(d,k):
    scale = 16*small_R(k)*(10*d+21)
    n = max(2,scale.bit_length()-1)
    while (1 << n) <= scale*(2*n+6):
        n += 1
    assert n == 2 or 1 << (n-1) <= scale*(2*n+4)
    return n


def recursion():
    print("first cutoff indices n (d=2, k=0..3)", [cutoff(2,k) for k in range(4)])
    # Enumerate every order of discovery on small two-level forests.
    # Every piece has unit size. The limit c also bounds parent fanout.
    # A state is a tuple of child counts for hidden parents and a count
    # of already free children. Test the child-before-parent case too.
    @lru_cache(None)
    def majorant(r,s,k):
        c = 2 + (k % 2)
        choices = [k]
        if r:
            choices.append(majorant(r-1,s+c,k+c))
        if s:
            choices.append(majorant(r,s-1,k+c))
        return max(choices)

    @lru_cache(None)
    def walk(groups,s,k):
        mass = len(groups)+sum(groups)+s
        assert k+mass <= majorant(len(groups),s,k)
        if mass == 0:
            return 1
        count = 0
        if s:
            count += s*walk(groups,s-1,k+1)
        for i,j in enumerate(groups):
            rest = groups[:i]+groups[i+1:]
            for child_first in range(1+int(j>0)):
                r1,s1,k1 = len(rest),s+j-child_first,k+1+child_first
                assert (r1,s1) < (len(groups),s)
                assert k1-k <= 2+(k%2) and s1-s <= 2+(k%2)
                count += (j if child_first else 1)*walk(rest,s1,k1)
        return count

    total = sum(walk(groups,0,0) for r in range(1,5)
                for groups in product(range(3),repeat=r))
    print("toy forests", sum(3**r for r in range(1,5)), "discovery orders", total)


if __name__ == "__main__":
    arithmetic()
    descent()
    recursion()
    print("PASS finite checks only. No evaluation of K_d, no formal proof.")
