"""Symbolic tests in polynomial rings, without reducing x^p to x.
Use Python with SymPy and assertions enabled. Coefficients are in F_p.
"""
from math import comb
import json
from sympy import ZZ, GF
from sympy.polys.rings import ring


def witt_add(x, y, p):
    # Solve the ghost equations in characteristic zero before reduction.
    z = []
    for m, (a, b) in enumerate(zip(x, y)):
        num = (a + b) * p**m
        for i, c in enumerate(z):
            e = p**(m-i)
            num += p**i * (x[i]**e + y[i]**e - c**e)
        assert all(int(v) % p**m == 0 for v in num.values())
        z.append(num.quo_ground(p**m))
    return z


def check(p, j, compare_sum=False):
    n, h = j+1, p**j
    names = ",".join(f"{s}{i}" for s in ("x","y") for i in range(n))
    R, *args = ring(names, ZZ)
    S, *X = ring(names, GF(p))
    x, y = X[:n], X[n:]
    unit = [R.one] + [R.zero]*j
    reduce_p = lambda g: S.from_dict(dict(g))
    shift = list(map(reduce_p, witt_add(args[:n], unit, p)))
    plus_p = [S.zero] + [a**p for a in x[:-1]]
    const = lambda f: S.ground_new(f.get((0,)*(n*2), S.domain.zero))
    def at(f, t):
        return f.compose(list(zip(x, t)))

    def orbit(f):
        a = [f]
        for _ in range(h):
            a.append(at(a[-1], shift))
        return a

    def diff(a, r):
        return sum((-1)**(r-k)*comb(r,k)*a[k] for k in range(r+1))

    # Every generator of the possible lower contamination, individually.
    basis = [orbit(z**(p**(j-i))) for i,z in enumerate(x)]
    for i, a in enumerate(basis):
        assert diff(a,h) == int(i==j)*S.one
        for l in range(j):
            z = diff(a, h-p**l)
            assert z-const(z) == (x[l] if i==j else S.zero)
        for m in range(n):
            observed = const(a[p**m])-const(a[0])
            assert observed == int(m==i)*S.one
    # Normalize the leading coefficient and calibrate all others on integers.
    mixed = [sum((i+1 if i<j else 1)*b[t] for i,b in enumerate(basis))
             for t in range(h+1)]
    recovered = []
    for l in range(j):
        z = sum(mixed[t] for t in range(0,h,p**l))
        recovered.append(z-const(z))
    correction = sum((const(mixed[p**i])-const(mixed[0]))*z**(p**(j-i))
                     for i,z in enumerate(recovered))
    assert recovered+[mixed[0]-correction] == x

    # Direct construction of the normalized generating series.
    def series(a):
        raw = [diff(a, h-k) for k in range(h+1)]
        assert raw[0] == S.one
        b = []
        for k,z in enumerate(raw):
            b.append(z-sum(const(raw[r])*b[k-r] for r in range(1,k+1)))
        return b

    b = series(basis[-1])
    assert b[1] == x[0]
    # Substitute T/(1-T) explicitly, then test both identities.
    c = [S.one]+[sum(comb(m-1,k-1)*b[k] for k in range(1,m+1))
                 for m in range(1,h+1)]
    for m, v in enumerate(c):
        assert at(v, shift) == sum(c[:m+1])
        target = S.zero if m%p else c[m//p]**p
        assert at(v, plus_p) == target
        if m:
            assert not const(v)
    # Two unrelated variable inputs ask for a stronger identity.
    first = "untested"
    if compare_sum:
        add = list(map(reduce_p, witt_add(args[:n],args[n:],p)))
        first = None
        for m in range(1,h+1):
            prod = sum(b[i]*at(b[m-i],y) for i in range(m+1))
            if at(b[m],add) != prod:
                first = m
                assert p in (2,3) and m == 6
                u, v = x[0]**p-x[0], y[0]**p-y[0]
                assert at(b[m],add)-prod == (u*v*(u+v) if p==2 else u*v)
                break
    if compare_sum and (p,j) in [(2,3),(3,2)]:
        assert first == 6
    return dict(p=p, digits=n, degree=h, differences_tested=n*n,
                normalized_terms=sum(len(v) for v in c), first_addition_failure=first)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases = [(p,j) for p,k in [(2,4),(3,3),(5,2),(7,1)] for j in range(k+1)]
    print(json.dumps([check(p,j,p**j<=9) for p,j in cases],indent=2))
