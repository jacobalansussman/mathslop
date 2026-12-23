"""Exact finite checks for How much must split? Python 3.10+ and SymPy."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import sympy as sp

if not __debug__:
    raise SystemExit("Enable assertions before running the checks.")

X, Y, K, D = sp.symbols('X Y K D')


def G(x, n):
    return sum(x**i for i in range(n))


def sylvester(a, b, var):
    """Determinant with the shifts of the first polynomial in the top block."""
    left = sp.Poly(a, var).all_coeffs()
    right = sp.Poly(b, var).all_coeffs()
    rows = [[0]*i + coeffs + [0]*(n-i-1)
            for coeffs, n in [(left, len(right)-1), (right, len(left)-1)]
            for i in range(n)]
    return sp.Matrix(rows).det(method="domain-ge")


def small_curves():
    critical, disc = [], [[], []]
    for n in (3, 5, 7):
        p = G(X, n)
        for c in (1, n):
            critical.append(sp.resultant(sp.diff(p, X), p-c*Y, X))
            for i, a in enumerate((p**2+c*p+c*c, 12*p**2-3*c*c)):
                assert sp.degree(a, X) == 2*(n-1)
                disc[i].append(int(sp.discriminant(a, X)) % 11)
    table = [[int(sylvester(a, b, Y)) % 11 for b in critical[i+1:]]
             for i, a in enumerate(critical[:-1])]
    assert table == [[2, 7, 1, 6, 8], [5, 10, 7, 2], [7, 9, 8], [3, 10], [4]]
    assert disc == [[3, 6, 3, 5, 1, 5], [5, 2, 9, 5, 5, 4]]
    for m, n in product((2, 4, 6), repeat=2):
        if (m, n) != (2, 2):
            assert (m*n-m-n)//gcd(m, n) - 1 >= 0
    return dict(critical_resultants_mod_11=table, discriminants_mod_11=disc)


def quadratic():
    # The conic for two different cubic-length types.
    a, b = 1, 1
    A, B = 1, 0
    odd_count = 0
    for n in range(200):
        assert a*a-3*b*b == -2
        assert (a % 4, b % 4) == [(1, 1), (1, 3), (3, 3), (3, 1)][n % 4]
        u, v = (a-1)//2, (3*b-1)//2
        assert G(v, 3) == 3*G(u, 3)
        if n % 2 == 1:
            assert u == (A+3*B)*(2*A+3*B)
            if u % 2 and v % 2:
                assert min(A+3*B, 2*A+3*B) > 1
                odd_count += 1
            A, B = 2*A+3*B, A+2*B
        a, b = 2*a+3*b, a+2*b
    # Pell norm and the two substitutions including the degenerate B=2 sum.
    A, B = 1, 0
    subs = 0
    for n in range(1, 100):
        A, B = 2*A+3*B, A+2*B
        if n % 2 == 0:
            continue
        x, z = (3*B-1)//2, A//2
        assert A*A-3*B*B == 1 and G(x, 3) == 3*z*z
        for u, f, c in ((3, 11, 1), (11, 5, 5), (23, 11, 11), (7, 7, 1)):
            h = c*(u-1)
            assert 4*u**f+2*h-4-6*h*B == 4*(u**f-1-h*x)
            assert 4*u**f-4-2*h*A == 4*(u**f-1-h*z)
            subs += 2
    return dict(conic_indices=200, odd_pairs=odd_count, substitutions=subs)


def homogenize(P, m, v):
    return sum(int(coeff)*v**(m-exp) for (exp,), coeff in P.terms())


def suffix(n, d, m, power, scale):
    # Compute G_{power+1}(n/d)/scale as an unreduced pair of polynomials.
    new = sum((n**j)*(d**(power-j)) for j in range(power+1))
    return new, scale*d**power, m*power


def diagonal():
    rows = nonunit = nontrivial = pell = 0
    for x in sp.primerange(3, 130):
        for f in (3, 5, 7, 11, 13):
            c = f if (x-1) % f == 0 else 1
            b = f-1
            y = G(x, f)//c
            for steps in ((), (3,), (5,), (3, 3)):
                z = y
                n, d, m = sp.Poly(X, X), 1, 1
                for g in steps:
                    scale = g if (z-1) % g == 0 else 1
                    n, d, m = suffix(n, d, m, g-1, scale)
                    z = G(z, g)//scale
                for a in (1, 2, 5):
                    P, den, deg = suffix(n, d, m, a, 1)
                    value = G(z, a+1)
                    assert P.eval(y) == den*value and P.degree() == deg
                    w = gcd(x**b, value)
                    first = homogenize(P, deg, c)
                    second = homogenize(P, deg, c*(1-x))
                    assert first and second and pow(first, b, w) == 0 and second % w == 0
                    assert (first - c**deg * P.eval(y)) % x == 0
                    assert (second - (c*(1-x))**deg * P.eval(y)) % (x**b) == 0
                    nonunit += int(den % x == 0)
                    nontrivial += int(w > 1)
                    rows += 1
    assert nonunit and nontrivial
    # A norm at the initial Pell edge, with the full denominator left intact.
    A, B = 1, 0
    for j in range(1, 30):
        A, B = 2*A+3*B, A+2*B
        if j < 3 or j % 2 == 0:
            continue
        x, y = (3*B-1)//2, A//2
        for a in (1, 2, 5):
            P, den, deg = suffix(sp.Poly(X, X), 1, 1, a, 1)
            norm = P*P.compose(sp.Poly(-X, X))
            assert all(i % 2 == 0 for (i,), c in norm.terms())
            at_root = sum(int(c)*3**(deg-i//2) for (i,), c in norm.terms())
            assert at_root != 0 and (at_root-3**deg*norm.eval(y)) % x == 0
            pell += 1
    return dict(suffix_cases=rows, denominator_not_invertible=nonunit,
                positive_gcd_log=nontrivial, initial_norms=pell)


def final_edges():
    degrees = []
    P = G(X, 3)
    for c, d in product((1, 3), repeat=2):
        F = P**2+d*P+d*d*(1+c)
        T = K*P+d*X
        for poly in (T, 3*T**2-d*d):
            R = sp.Poly(sp.resultant(F, poly, X), K)
            d0 = int(R.degree())
            assert d0 in (4, 8) and all(R.eval(k) != 0 for k in range(1, 1001))
            degrees.append(d0)
    for c in (1, 3):
        F = (P+3*(1+c))**2-3*P
        R = sp.Poly(sp.resultant(F, D*X**2-1, X), D)
        assert R.degree() == 4 and all(R.eval(d) > 0 for d in range(1, 1001))
        degrees.append(int(R.degree()))
    assert Q(19, 20)*Q(26, 25) == Q(247, 250) < 1
    assert Q(11, 10)*Q(8, 3) < 3
    assert Q(31, 10)*3 < 11-1
    # Ratios in the contradiction in units of log N.
    s = Q(4, 19)
    h_min = (1-2*s)/3
    assert 2*s + (3-Q(1, 4))*s == 1
    assert s/h_min == Q(12, 11) < Q(8, 7)
    assert 4*(s/h_min-1) < Q(1, 2)
    return dict(degrees=degrees, parameter_checks=len(degrees)*1000,
                split_boundary=str(s), minimum_euler_weight=str(h_min))


def cuts():
    # All labelled graphs through 5 vertices. Check that chord readings complete
    # the incidence equations, and test the identity giving every cut.
    graphs = cuts_tested = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            E = [e for j, e in enumerate(edges) if (mask >> j) & 1]
            m = len(E)
            inc = sp.zeros(n, m)
            comps = list(range(n))
            reads = []
            flow = [[0]*n for _ in range(n)]
            for j, (u, v) in enumerate(E):
                inc[u, j], inc[v, j] = 1, -1
                a, b = comps[u], comps[v]
                if a == b:
                    reads.append(j)
                else:
                    comps = [a if v0 == b else v0 for v0 in comps]
                flow[u][v], flow[v][u] = j+2, 2*j+3
            assert m-inc.rank() == len(reads) == m-n+len(set(comps))
            if reads:
                inc = inc.col_join(sp.eye(m)[reads, :])
            assert inc.rank() == m
            net = [sum(flow[i][j]-flow[j][i] for j in range(n)) for i in range(n)]
            for A in range(1 << n):
                inside = [(A >> i) & 1 for i in range(n)]
                measured = sum(flow[i][j] for i in range(n) for j in range(n)
                               if inside[i] and not inside[j])
                weight = sum(flow[i][j]+flow[j][i] for i, j in E if inside[i] != inside[j])
                assert 2*measured == weight+sum(b*z for b, z in zip(net, inside))
                cuts_tested += 1
            graphs += 1
    return dict(graphs=graphs, cuts=cuts_tested)


if __name__ == "__main__":
    print(json.dumps({f.__name__: f() for f in
                      [small_curves, quadratic, diagonal, final_edges, cuts]}, indent=2))
