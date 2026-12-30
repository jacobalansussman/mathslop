"""Local examples and symbolic checks for RankOne.md. Python 3 and SymPy."""
from math import gcd
from sympy import Poly, Rational, diff, isprime, symbols

X = symbols("X")


def geometric(a, x):
    if isinstance(x, int):
        return (x**(a+1)-1)//(x-1)
    return sum(x**j for j in range(a+1))


def check_block(q, p, n):
    assert isprime(q) and isprime(p) and n % 2 == 1
    assert geometric(2, q) == p and n % q == 0 and n % (q*q) != 0
    out = geometric(n-1, p)
    P, rem = divmod(out, q)
    assert not rem and P > 1 and gcd(P, p*q) == 1


def check_critical_points(a):
    g = geometric(a, X)
    dg = diff(g, X)
    assert Poly((X-1)**2*dg - a*X**(a+1) + (a+1)*X**a - 1, X).is_zero
    assert Poly(g - (a+1)*X**a - (1-X)*dg, X).is_zero
    assert Poly(dg, X).sqf_part().degree() == a-1
    assert (dg.subs(X, -Rational(1, 2)) == 0) == (a == 2)


if __name__ == "__main__":
    for j in range(100):
        check_block(3, 13, 18*j+3)
    for q in (3, 5, 17, 41, 59, 71, 89, 101):
        check_block(q, q*q+q+1, q)
    for a in range(2, 82, 2):
        check_critical_points(a)
    for d in range(1, 60, 2):
        assert Poly(geometric(2, (X**d-1)/2)-(X**(2*d)+3)/4, X).is_zero
        for m in range(1, d, 2):
            for u in (2, 3, 11):
                assert (u**d-1)*(u**m+1) > (u**d+1)*(u**m-1)
    print("Checked 100 fixed-label blocks, 8 prime pairs, 40 derivatives and 30 odd degrees.")
