"""Exact checks for Prime-graph.tex. Run with Python 3.11+ and SymPy 1.14."""
from itertools import product
from math import factorial
import sympy as sp

if not __debug__:
    raise RuntimeError("Use assertions (no -O).")


def geometric(x, n):
    return (x**n - 1) // (x - 1)


def pq(d, x, j):
    def poly(s):
        if j == 1:
            return (d + 2*s)*x - 2*d
        return (d+s)*(d+2*s)*x*x - 6*d*(d+s)*x + 6*d*d
    return poly(1), poly(-1)


def symbolic():
    d, x = sp.symbols("d x")
    # The coefficient of X^k in (1-X)^e, as a rational function of e.
    def root(e, n):
        return sum(x**k * sp.prod(i-e for i in range(k))/factorial(k)
                   for k in range(n+1))
    T = d**2 + ((d+1)**2 - 1)*x + (d+1)*(d+2)*x*x
    assert sp.cancel(T - d*d*root(-(d+2)/d, 2)) == 0
    for j in (1, 2):
        P, Q = pq(d, x, j)
        R = sp.Poly(sp.cancel(P - Q*root(2/d, 2*j)), x)
        assert all(sp.cancel(R.nth(i)) == 0 for i in range(2*j+1))
        assert sp.cancel(R.nth(2*j+1)) != 0
    # Logarithmic identities, with arbitrary offsets log I.
    Y, Z, T, U, V, a, b, iz, it, iu = sp.symbols("Y Z T U V a b iz it iu")
    rows = [Y+(b-1)*T-a*Z-iz, Z+(a-1)*U-b*T-it, T+(b-1)*V-a*U-iu]
    lhs = (a-1)*(b-1)*(V-T) - (T-Y) - iz-it - (a-1)*(it+iu)
    assert sp.expand(lhs-rows[0]-a*rows[1]-(a-1)*rows[2]) == 0
    # Mod y^2 at the two suppliers of a degree-three vertex, y = x^2+x+1.
    y = x*x+x+1
    assert sp.rem((1+y)**3-x**3-(4-x)*y, y*y, x) == 0
    assert sp.rem(1-x**3-(1-x)*y, y*y, x) == 0
    print("Symbolic checks passed for (4), (6), (8) and the two leaf expansions.")


def lift(f, p, depth):
    """One digit at a time, independently of the closed forms in the note."""
    u, m = 1, p
    assert f(u, m) % m == 0
    for _ in range(1, depth):
        mod = m*p
        a = (f(u, mod) % mod) // m
        slope = ((f(u+m, mod)-f(u, mod)) % mod) // m
        u += m*((-a*pow(slope, -1, p)) % p)
        assert 0 <= u < mod and f(u, mod) % mod == 0
        m = mod
    return u


def residues():
    tests = [0, 0]
    for b in range(2, 90, 2):
        d = b-1
        for p in sp.primerange(2*(b+1)+1, 2500):
            if (p-1) % (2*(b+1)):
                continue
            T = lift(lambda z, m: pow(z, d, m)*pow(1-p, b+1, m)-1, p, 3)
            num = d*d+(b*b-1)*p+b*(b+1)*p*p
            assert (d*d*T-num) % p**3 == 0
            if p > (b+2)**2:
                assert d*d*p*p < num < p**3 and T > p*p
            tests[0] += 1
            if d < 5:
                continue
            R = lift(lambda z, m: pow(z, d, m)-(1-p)**2, p, 5)
            for j in (1, 2):
                mod = p**(2*j+1)
                P, Q = pq(d, p, j)
                assert 0 < Q < P and (Q*R-P) % mod == 0
                assert (Q*(R+mod//p)-P) % mod != 0
                tests[1] += 1
    print(f"Independent residue lifts for (4) = {tests[0]}")
    print(f"Padé congruences and rejected top-digit perturbations = {tests[1]} each")


def inequalities():
    # Initial cases of the real inequalities, using rational lower sums for exp.
    exp_lower = lambda x: sum(x**i / factorial(i) for i in range(12))
    assert exp_lower(sp.Rational(7, 10)) > 2
    assert exp_lower(sp.Rational(5, 2)) > 10
    assert 3*14 > 14*sp.Rational(5, 2) and 14 > 5+7
    assert 2**5 * 29**2 > 7**5
    assert 11**3*5**4 < 2**3*10**3*4**4
    assert 11**5 > 50*5**5 and 11**3 > 5*5**3
    assert 7*2**5 < 3**5 and 2**(9-2+8) > 3**8
    pairs = 0
    for B in range(4, 204, 2):
        for A in range(B+2, 602, 2):
            if A == 8:
                continue
            delta = (A-B+1)*(B-1)-2*(A-1)
            assert (delta < 0) == ((A, B) == (6, 4))
            if B >= 6 and A <= 2*B:
                assert 4*(A-1)*(B-1) >= (2*A-6)*A+4
                assert 3*(B-1) <= 5*(B-3)
            pairs += 1
    for v in range(5, 120, 2):
        assert 2**(v-2)*(v-1) > v*v
        for n in (v+2, v+4, 3*v):
            assert (2*v+1)**((n-2)*(v-2)) > 2**(v-2)*v**((n-2)*(v-2)+n-1)
    for x in range(7, 5000, 6):
        rep = 1+3*x+6*x*x
        assert 0 < rep < x**3 and rep % 2 == 0
    print(f"Checked exponent pairs = {pairs}, one-way size tests = {58*3}")


def orientations():
    # Exhaust all words through the first forbidden length. Every longer word
    # contains a length-14 word. H means the higher exponent.
    survivors = []
    for n in range(1, 15):
        count = 0
        for high in (0, 1):
            profile = [(i+high) % 2 for i in range(n)]
            for w in product('LR', repeat=n):
                if 'RL' in ''.join(w):
                    continue
                if any((w[i:i+7] == ('L',)*7 and profile[i])
                       or (w[i:i+7] == ('R',)*7 and profile[i+6])
                       for i in range(n-6)):
                    continue
                count += 1
        survivors.append(count)
    assert survivors[-2] > 0 and survivors[-1] == 0
    print("Surviving orientation words by length 1..14 =", survivors)
    # Directed windows of five following vertices. Codes are forward, reverse,
    # or mutual. Require an exit across each prefix with a one-way entrance.
    windows = 0
    for tail in product('FRM', repeat=4):
        word = 'F'+''.join(tail)
        if 'R' in word:
            continue
        if 'FFF' in word or 'FMF' in word:
            continue  # would send an entire square from a single output
        assert word.startswith('FMM') or word.startswith('FFMM')
        windows += 1
    print("One-way windows surviving the preliminary exit and square tests =", windows)


def budgets():
    # The abstract tests verify inequalities on finite ranges. Their
    # all-parameter proofs are on pages 8-10.
    for t, V in product(range(36), range(50)):
        if t and V:
            assert 3**t*(1+V)-3 >= 2*t+V
        elif V:
            assert 2*(1+V)-3 >= V
        elif t >= 2:
            assert 3**t-3 >= 2*t
    cases = 0
    for c, e in product(range(1, 401), (0, 1)):
        R = 2*c-2+e
        for L in range(R+1):
            H = R+L
            removed = H+L+e+2
            paths = (3*H-L+e+4)//2
            assert paths <= 5*c and removed <= 6*c
            assert removed + 27*paths <= 141*c
            cases += 1
    for s, J in product(range(100), repeat=2):
        for small in (0, 1):
            b = 2*s+J+small
            assert b + 19*(2*b+J-small)//2 <= 40*(s+J)+10
    print(f"Degree and cycle budgets = {cases}, omission budgets = 20000")


def examples():
    # Inspect a nearby arithmetic example. Three real rows force a very
    # specific additional length at the first degree-three branch.
    x, y = 3, 13
    assert geometric(x, 2+1) == y
    u, v = geometric(y, x)//x, geometric(y**x, x)//x
    assert (u, v) == (61, 1609669) and sp.isprime(u) and sp.isprime(v)
    assert geometric(y, 9) == x*x*u*v
    for q in (u, v):
        assert sp.n_order(q, y) == 3
        for j in range(6):
            n = 3*y**j
            assert pow(q, n, y**(j+1)) == 1
            assert pow(q, n, y**(j+2)) != 1
    print("At a leaf 3^2 attached to a degree-three 13^8, the remaining two neighbors must absorb at least 5 powers of 13 in their lengths.")


if __name__ == '__main__':
    symbolic()
    residues()
    inequalities()
    orientations()
    budgets()
    examples()
    print("All checks passed. The general proof remains a mathematical draft.")
