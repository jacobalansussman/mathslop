"""Exact samples for OrderTransfer.md, Python 3 + SymPy.
Run without -O. These tests cannot establish the height hypothesis or theorems.
"""
import math
from collections import Counter

import sympy as sp

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

x = sp.Symbol("x")
counts = Counter()


def poly(expr):
    return sp.Poly(expr, x, domain=sp.ZZ)


def has_simple_root(f, p):
    z = f.set_modulus(p)
    return z.degree() > 2 * z.gcd(z.diff()).degree()


def unsplit(ell, D):
    J, L = (ell-1)*D, ell*D
    modulus = poly(sp.cyclotomic_poly(L, x))
    assert modulus == poly(sum(x**(i*D) for i in range(ell)))
    base = poly(sum(x**(i*D) for i in range(ell-1)))
    for k in range(L):
        rem = poly(x**k).rem(modulus)
        assert rem == (poly(x**k) if k < J else -poly(x**(k-J))*base)
        assert rem.eval(-3) % 2 == rem.eval(3) % 2 == int(k < J)
        counts["unsplit remainders"] += 1
    for i in range(1, D):
        if math.gcd(i, D) != 1:
            continue
        f = modulus - poly(x**i)*base
        G = poly(x**D-1)*f
        left = poly((x**D-x**i)*x)*G.diff() - poly(L*x**D-(J+i)*x**i)*G
        b = poly(L*x**(D-i)-(L-i)*x**D-(J+i)+J*x**i)
        assert left == poly(x**i)*b
        assert b.content() == 1 and b.eval(1) == 0 and b.degree() == D
        assert f.eval(1) == f.eval(-1) == f.eval(0) == 1
        for p in sp.primerange(2, 44):
            assert has_simple_root(f, p)
            counts["unsplit simple-root tests"] += 1


def val(a, p):
    if not a:
        return math.inf
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def split(r):
    t = (r-1)//2
    u = r*x*x
    cyc = poly(sum(u**j for j in range(r)))
    factors = cyc.factor_list()[1]
    assert len(factors) == 2
    for A, multiplicity in factors:
        s = int(A.nth(1))//r
        assert multiplicity == 1 and s in (-1, 1)
        assert A.degree() == r-1 and A.LC() == r**t
        assert A.nth(0) == 1 and A.nth(2) == r*(r+1)//2
        assert A.set_modulus(2) == poly(sp.cyclotomic_poly(r, x)).set_modulus(2)
        assert all(val(A.nth(i), r) >= (i+1)//2 for i in range(r))
        for k in range(r):
            R = poly(u**k).set_domain(sp.QQ).rem(A.set_domain(sp.QQ)).set_domain(sp.ZZ)
            if k < t:
                assert R == poly(u**k)
            elif k == t:
                assert R == poly(u**k)-A and sp.sign(R.LC()) == -s
            else:
                assert R.degree() >= r-3
                assert R.set_modulus(2) == poly(x**(2*k-r)).set_modulus(2)
            counts["split remainders at zero offset"] += 1
        assert poly(r*x**2)*R == poly(1)-poly(1-s*r*x)*A
        assert R.nth(0) == t and R.nth(r-2) == s*r**t
        assert R.nth(r-3) == (r-1)*r**(t-1)
        assert all(val(R.nth(i), r) >= (i+1)//2 for i in range(r-2))
        assert (r-3) % 4 == 2
        counts["last-power polygons"] += 1
        if r == 5:
            offset(A, r, r, range(r*r))
        elif r == 13:
            offset(A, r, r, [78+1, 78+6, 168, 165])


def offset(A, r, D, powers):
    v = r**((D-1)//2)*x**D
    B = poly(A.as_expr().subs(x, v))
    for l in powers:
        b, j = divmod(2*l, D)
        if not j:
            continue
        # Construct (11) in the scaled variable by division over Q.
        R = sp.Poly((r*x*x)**l, x, domain=sp.QQ).rem(B.set_domain(sp.QQ))
        assert all(c.q == 1 for c in R.all_coeffs())
        R = R.set_domain(sp.ZZ)
        assert R.degree() < B.degree() and all(R.nth(i) == 0 for i in range(j))
        if R.eval(1) % 2:
            continue
        assert b in (r-1, 2*r-1)
        assert math.gcd(j, D) == 1
        for Q in (1, 3, 7):
            for sign in (-1, 1):
                f = B + R.mul_ground(sign*Q)
                assert f.eval(0) == 1 and f.degree() == (r-1)*D
                for p in (2, 3, 5, 7, 11):
                    if p == r:
                        continue
                    assert has_simple_root(f, p)
                    counts["split simple-root tests outside r"] += 1
                # Replace x by z/sqrt(r), then reduce modulo sqrt(r).
                assert all(val(f.nth(i), r) >= (i+1)//2 for i in range(f.degree()+1))
                g = poly(sum((f.nth(i)//r**(i//2))*x**i
                             for i in range(0, f.degree()+1, 2)))
                z = g.set_modulus(r)
                assert z.degree() == f.degree() and z.gcd(z.diff()).degree() == 0
                counts["split separability tests at r"] += 1


if __name__ == "__main__":
    for ell, D in [(3, 1), (3, 3), (3, 9), (5, 5), (7, 7), (11, 11)]:
        unsplit(ell, D)
    for r in (5, 13, 17, 29, 37, 41):
        split(r)
    print("SymPy", sp.__version__)
    for key in sorted(counts):
        print(key, counts[key])
