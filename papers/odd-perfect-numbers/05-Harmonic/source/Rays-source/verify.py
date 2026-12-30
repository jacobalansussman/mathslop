"""Exact finite checks for Rays.md. Python 3 with SymPy. Run without -O."""
from fractions import Fraction
from itertools import product

from sympy import Poly, QQ, Rational, ZZ, discriminant, isprime, symbols

X, Y = symbols("X Y")


def geom(f, d):
    """S_d(f) for a scalar or polynomial f."""
    out = 1
    for _ in range(d):
        out = out * f + 1
    return out


def valuation(a, p):
    """Finite p-order of a nonzero integer or rational."""
    r = Fraction(a)
    assert r
    i = 0
    n, m = abs(r.numerator), r.denominator
    while n % p == 0:
        i += 1
        n //= p
    while m % p == 0:
        i -= 1
        m //= p
    return i


def disk_checks():
    # Expand the actual iterates at 1. Test the lower polygon of each whole
    # polynomial, including inhomogeneous choices of the small cofactors.
    count = 0
    for p, depth in [(3, 6), (5, 3), (7, 2), (11, 2)]:
        d = p - 1
        for digits in product(range(2), repeat=depth):
            f = Poly(1 + X, X, domain=QQ)
            prev = Fraction()
            for i, digit in enumerate(digits, 1):
                c = p * (1 + 2 * p * digit)
                f = geom(f, d).mul_ground(Rational(1, c))
                size = f.degree()
                assert size == d**i
                v0 = valuation(f.nth(0), p)
                r = Fraction(v0 - valuation(f.LC(), p), size)
                assert r == (1 + prev) / d
                assert prev < r < Fraction(1, d - 1)
                for (j,), a in f.terms():
                    assert valuation(a, p) + j * r >= v0
                prev = r
                count += 1
    # The tower 7 -> 19 -> 127 -> 5419 consists of genuine prime steps.
    v = 7
    for target in [19, 127, 5419]:
        assert isprime(v) and isprime(target)
        assert geom(v, 2) == 3 * target
        v = target
    # Genuine finite returns are allowed. These are a two-way pair of arrows.
    assert geom(11, 4) == 5 * 3221
    assert geom(3221, 4) % 11 == 0
    print("whole shifted Newton polygons:", count)


def branch_checks():
    for d in range(2, 26, 2):
        f = Poly(geom(X, d), X, domain=ZZ)
        assert f.diff().sqf_part().degree() == d - 1
        crit = Poly(discriminant(f.as_expr() - Y, X), Y)
        assert crit.degree() == d - 1
        assert crit.sqf_part().degree() == d - 1
    print("even exponents with simple distinct critical values:", 12)


def frame_checks():
    # Synthetic two-row exit map, each column misses at least one copy.
    # At (p,q) satisfying q^m || S_a(p), compare ordinary q-orders
    # of the exact inverse logarithmic Jacobian with (8) in the cases
    # where both exit coordinates and S'_a(p) are units at q.
    # No asymptotic independence or height hypothesis is tested here.
    from sympy import Matrix, factorint
    count = multi = 0
    for a in [2, 4, 6]:
        for p in range(3, 500, 2):
            if not isprime(p):
                continue
            A = geom(p, a)
            deriv = sum(k * p**(k - 1) for k in range(1, a+1))
            for q, m in factorint(A).items():
                if q <= a+1 or deriv % q == 0:
                    continue
                b = 2 * (m + 1)
                B = geom(q, b)
                D = sum(k * q**(k - 1) for k in range(1, b+1))
                # T1 = A/q^m, T2 = B. Coordinates are taken at this point.
                jac = Matrix([[Rational(deriv, A), -Rational(m, q)],
                              [0, Rational(D, B)]])
                inv = jac.inv()
                for i, expected in [(0, m-1), (1, 0)]:
                    assert min(valuation(u, q) for u in inv.row(i) if u) == expected
                count += 1
                multi += (m > 1)
    assert multi > 0
    print("inverse Jacobian valuation examples:", count, "including repeated:", multi)


if __name__ == "__main__":
    assert __debug__
    disk_checks()
    branch_checks()
    frame_checks()
