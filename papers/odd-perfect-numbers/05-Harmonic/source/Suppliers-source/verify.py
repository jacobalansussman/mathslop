"""Check (7)--(9) and the example using exact arithmetic. Python 3 + SymPy."""
from math import isqrt
from sympy import Poly, QQ, Rational, binomial, cyclotomic_poly, symbols

X = symbols('X')

def representative(d, m, k):
    phi = Poly(cyclotomic_poly(d, X), X, domain=QQ)
    # Build the unreduced binomial expansion in the polynomial ring.
    step = Poly(X**d - 1, X, domain=QQ)
    a = Poly(0, X, domain=QQ)
    for j in reversed(range(m)):
        a = a * step + Poly(binomial(-Rational(k, d), j), X, domain=QQ)
    return (a * Poly(X**k, X, domain=QQ)).rem(phi**m)

def leading(ell, m, u):
    h = ell-u
    return sum((-1)**(m-j) * binomial(m,j) *
               binomial(Rational(j+1,ell)-1,m-1)
               for j in range(h-1,m+1,ell))

def prime(n):
    return n>=2 and all(n % i for i in range(2,isqrt(n)+1))

def main():
    count = 0
    for ell, s in [(3,1),(5,1),(7,1),(11,1),(13,1),(3,2),(5,2),(3,3)]:
        d, e = ell**s, ell**(s-1)
        f = Poly(cyclotomic_poly(d,X), X, domain=QQ)
        for m in range(1,9):
            for k in range(1,d):
                R = representative(d,m,k)
                count += 1
                assert (R-Poly(X**k,X,domain=QQ)).rem(f).is_zero
                # Equivalently all jets through order m-1 beyond the value vanish.
                assert R.diff().rem(f**(m-1)).is_zero
                assert R.degree()<m*f.degree()
                if k % e:
                    assert R.nth(0)==0
                    continue
                u = k//e
                top = m*f.degree()-e
                assert R.nth(top)==leading(ell,m,u)
                if R.nth(0)!=0:
                    assert ell-u <= m and R.degree()==top
                    assert (R.LC()>0)==((ell-u)%2==0)
                    if m<=2 and R.LC()>0:
                        assert m==2
                        assert R.eval(1)==(ell-1)**2
                        assert R.clear_denoms()[0] % 2

    R = representative(3,3,1)
    p, q = 97, 3169
    v = int(R.eval(p))
    assert v==R.eval(p)==5875516237
    assert all(prime(z) for z in (p,q,v,3361,107581))
    assert p*p+p+1==3*q
    assert v*v+v+1==3*q**3*3361*107581 and v<q**3
    assert ((R**2+R+1)*9 ==
            Poly((X**2+X+1)**3*(4*X**4+8*X**3+17*X**2+13*X+19),
                 X,domain=QQ))
    print(count, "representatives checked")
    print("Triple example verified", (p,q,v))

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, checks use assert")
    main()
