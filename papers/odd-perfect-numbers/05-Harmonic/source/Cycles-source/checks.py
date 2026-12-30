"""Exact finite checks for the directed-cycles draft. Python 3.12, standard library."""
from itertools import product, combinations
from math import gcd, isqrt
from fractions import Fraction

if not __debug__:
    raise SystemExit("Enable assertions.")


def primes(n):
    return [v for v in range(2, n+1)
            if all(v % i for i in range(2, isqrt(v)+1))]


def S(a, x):
    return sum(x**i for i in range(a+1))


def derivative(a, x):
    return sum(i*x**(i-1) for i in range(1, a+1))


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def add(f, g, p):
    r = list(f) + [0]*max(0, len(g)-len(f))
    for i, c in enumerate(g):
        r[i] = (r[i]+c) % p
    return trim(r)


def multiply(f, g, p):
    r = [0]*(len(f)+len(g)-1)
    for i, c in enumerate(f):
        for j, d in enumerate(g):
            r[i+j] = (r[i+j]+c*d) % p
    return trim(r)


def poly_gcd(f, g, p):
    f, g = f.copy(), g.copy()
    while g:
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            offset, factor = len(f)-len(g), f[-1]*inv % p
            for i, c in enumerate(g):
                f[i+offset] = (f[i+offset]-factor*c) % p
            trim(f)
        f, g = g, f
    return f


def compose(letters, p):
    f = [0, 1]
    for d in letters[::-1]:
        v = [1]
        for _ in range(d):
            v = add(multiply(v, f, p), [1], p)
        f = v
    return f


def chain_reductions():
    count = simple = 0
    for n in range(1, 5):
        for deg in product([2, 4, 6], repeat=n):
            if any(x == y for x, y in zip(deg, deg[1:])):
                continue
            for p in primes(31):
                if p == 2:
                    continue
                f = compose(deg, p)
                df = trim([i*f[i] % p for i in range(1, len(f))])
                assert df
                count += 1
                if p == deg[0]+1:
                    continue
                # f/gcd(f,f') has a root that is not a root of gcd(f,f').
                g = poly_gcd(f, df, p)
                square = multiply(g, g, p)
                assert len(poly_gcd(f, square, p)) < len(f)
                simple += 1
    print("Nonzero composite derivatives / simple-root checks", count, simple)


def local_checks():
    count = lifts = 0
    for T in primes(5000)[1:]:
        X = S(2, T)
        if any(X % k == 0 for k in range(2, isqrt(X)+1)):
            continue
        assert T % 3 != 1
        for r in [T, -1-T]:
            k = (-pow(2*r+1, -1, X)) % X
            assert (3*k-2*r-1) % X == 0
            assert S(2, r+k*X) % (X*X) == 0
            if T > 20:
                assert S(2, r+k*X)*(X-1) > X**4
            lifts += 1
    for p in primes(97)[1:]:
        for a in range(2, 18, 2):
            assert S(a, p) < p**(a-2)*S(2, p+1)
            for b in range(2, 18, 2):
                # (T-1)^2 S'_b(T)=b T^(b+1)-(b+1)T^b+1.
                assert (p-1)**2*derivative(b, p) == (b*p-b-1)*p**b+1
                for m in range(2, a):
                    assert b*(m-1) >= m+1 or (m,b) == (2,2)
                    count += 1
    print("Degree exclusions / lifted residues", count, lifts)


def gates():
    # Check the exact inequalities and their unique boundary cases.
    entries = [(b,m) for b in range(2,202,2) for m in range(1,101)
               if m*b <= m+1]
    assert entries == [(2,1)]
    equality = [(c,i,j) for c in range(2,202,2)
                for i in range(1,101) for j in [1,2]
                if (i+j)*(c-1) <= c]
    assert equality == [(2,1,1)]
    for d in [4, 6, 10, 1000]:
        for c in range(2,202,2):
            for j in [1,2]:
                assert Fraction(1,d)+Fraction(j,c)+2 < 2+j
    print("Surviving tuples in the first two inequalities", entries, equality)


def analytic_weights():
    # Exact eigenvalue ranges of a geometric sum on the Laurent polynomial
    # z(t)=sum c[k] t^k. Terms of weight zero include the constant in S_a.
    count = 0
    for n in range(1,4):
        for exps in combinations(range(-3,4),n):
            for coefs in product([-2,-1,1,2], repeat=n):
                z = dict(zip(exps, coefs))
                f = {0: 1}
                for a in range(1,7):
                    nxt = {0: 1}
                    for k,v in f.items():
                        for e,c in z.items():
                            nxt[k+e] = nxt.get(k+e,0)+v*c
                    f = {k:v for k,v in nxt.items() if v}
                    if a % 2 == 0:
                        assert f
                        assert min(f) == a*min(0,*exps)
                        assert max(f) == a*max(0,*exps)
                        count += 1
    print("Laurent polynomial endpoint checks", count)


def corollary():
    for t in range(-20, 1001):
        assert S(2,S(4,t)) == (t*t-t+1)*(
            t**6+3*t**5+5*t**4+6*t**3+7*t**2+6*t+3)
    for d in (2,4,6,10,12,16,18):
        for t in range(2,120):
            u = S(d,t)
            if gcd(d+1,u) == 1:
                assert S(d,u) % (d+1) == 0
    print("Composition identity evaluations", 1021)


if __name__ == "__main__":
    chain_reductions()
    local_checks()
    gates()
    analytic_weights()
    corollary()
