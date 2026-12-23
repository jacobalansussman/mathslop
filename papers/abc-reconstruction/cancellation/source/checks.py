"""Exact finite checks for Where the prime factors go. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd

if not __debug__:
    raise SystemExit("Rerun with assertions enabled.")


def G(x, n):
    return sum(x**i for i in range(n))


def margins():
    g = 8**8
    assert Q(g + 1, g - 1) < Q(21, 20)
    assert Q(3*g + 1, g - 1) < Q(31, 10)
    slopes = {
        "two_suppliers": Q(11, 10)*(Q(3, 4) + Q(2, 16)),
        "three_and_large": Q(11, 10)*(Q(1, 2) + Q(3, 16)),
        "two_returns": Q(11, 10)*Q(3, 4),
        "mixed_large": Q(21, 20)*(Q(2, 16) + Q(2, 4)),
        "mixed_five": Q(21, 20)*(Q(3, 4) + Q(1, 6)),
    }
    assert max(slopes.values()) == Q(77, 80)
    assert Q(11, 10)*Q(8, 3) == Q(44, 15) < 3
    assert 17 - 1 - 3*Q(31, 10) == Q(67, 10) > 0
    for f in range(5, 501):
        assert f - Q(11, 10)*Q(f+3, 2) == Q(9*f-33, 20) > 0
    for b in range(3, 501):
        assert b - Q(11, 10)*Q(b+1, 2) == Q(9*b-11, 20) > 0
    return {k: str(v) for k, v in slopes.items()}


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def squarefree(poly, p):
    a = [c % p for c in poly]
    assert a[-1]
    b = trim([i*a[i] % p for i in range(1, len(a))])
    degrees = [len(a)-1]
    while b:
        degrees.append(len(b)-1)
        while len(a) >= len(b):
            k = a[-1]*pow(b[-1], -1, p)
            offset = len(a)-len(b)
            for j, coeff in enumerate(b):
                a[offset+j] = (a[offset+j]-k*coeff) % p
            trim(a)
        a, b = b, a
    assert len(a) == 1
    return degrees


def small_cases():
    # Coefficients in order of ascending degree.
    polynomials = [[-3, 12, 12, 12, 12],
                   [31, 7, 8, 9, 10, 4, 3, 2, 1],
                   [-63, 24, 36, 48, 60, 48, 36, 24, 12]]
    for t in range(-5, 6):
        P = G(t, 5)
        assert [sum(c*t**i for i, c in enumerate(poly)) for poly in polynomials] == [
            12*P-15, P**2+5*P+25, 12*P**2-75]
    assert pow(2, 32, 641) == 640 and pow(2, 64, 641) == 1
    target = 5*G(2, 5) % 641
    assert target == 155
    roots = [u for u in range(641) if G(u, 5) % 641 == target]
    assert roots == []
    return {"gcd_degree_sequences_mod_11": [squarefree(p, 11) for p in polynomials],
            "residues_checked": 641, "target": target, "roots": roots}


def arithmetic():
    # Test the two Pell substitutions as identities without assuming primality.
    a, b = 1, 0
    cases = 0
    for m in range(1, 122):
        a, b = 2*a + 3*b, a + 2*b
        if m % 2 == 0:
            continue
        x, z = (3*b-1)//2, a//2
        assert a*a - 3*b*b == 1 and G(x, 3) == 3*z*z
        assert 4*x == 6*b-2 and 4*z == 2*a
        for f, u in [(5, 11), (17, 103), (257, 1543)]:
            B = f*(u-1)
            # With eta=a+b sqrt(3), the conjugate pairs have zero irrational part.
            for t, v in [(x, 4*u**f+2*B-4-6*B*b), (z, 4*u**f-4-2*B*a)]:
                assert v == 4*(u**f-1-B*t)
                cases += 1
    # Check primitivity and the lower height bound in the elimination step.
    num = 0
    for A, B, r in product(range(2, 26), range(2, 26), range(2, 18)):
        if A == B:
            continue
        triple = (B*(1+A*r), -A*(1+B*r), A-B)
        assert sum(triple) == 0 and gcd(*triple) <= abs(A-B)
        assert max(map(abs, triple)) > r*gcd(*triple)
        num += 1
    assert G(313, 3) == 3*181**2 and G(11, 4+1) == 5*3221
    return {"pell_substitutions": cases, "eliminations": num}


def counting():
    # L labels, E supplied by Euler, disjoint defect charges d1 and d2.
    # B absorbs exceptional rows and singleton outputs in this finite model.
    count = 0
    for L in range(9):
        for E, d1, d2, B, extra in product(range(L+1), range(8), range(8), range(5), range(4)):
            delta = d1+d2+extra
            M = max(0, max(0, 2*L-E-d1)+max(0, L-d2)-B)
            for m in range(M, M+4):
                T = m+L+delta-1
                if T < 2*m:
                    continue
                assert T >= 4*L-E-(B+1) >= 3*L-(B+1)
                assert L+T-2*m <= 2*delta+B+1
                count += 1
    return {"abstract_ledgers": count}


def ranks():
    # Two independent two-bit witnesses over F_2. A map is a tuple of row masks.
    def apply(matrix, w):
        return sum(((row & w).bit_count() % 2) << i for i, row in enumerate(matrix))

    def rank(matrix, dim):
        size = len({apply(matrix, w) for w in range(1 << dim)})
        k = size.bit_length()-1
        assert size == 1 << k
        return k

    examples = []
    for a, b, c in product(range(4), repeat=3):
        image = {apply((b, c), i) for i in range(4) if apply((a,), i) == 0}
        assert len(image) == 1 << (rank((a, b, c), 2)-rank((a,), 2))
        examples.append((a, b, c, image))
    for (a, b, c, X), (d, e, f, Y) in product(examples, repeat=2):
        H = (a, d << 2)
        T = (b, c, e << 2, f << 2)
        ST = (b ^ (e << 2), c ^ (f << 2))
        distance = 2*rank(H+ST, 4)-rank(H+T, 4)-rank(H, 4)
        assert len({x ^ y for x in X for y in Y}) == len(X & Y)*(1 << distance)
    assert max(abs(2*x-y-z) for x, y, z in product([-1, 1], repeat=3)) == 4
    return {"binary_outputs": len(examples), "ordered_pairs": len(examples)**2}


if __name__ == "__main__":
    print(json.dumps({check.__name__: check() for check in
                      [margins, small_cases, arithmetic, counting, ranks]}, indent=2))
