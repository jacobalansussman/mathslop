"""Rebuild the finite certificate, rerun adaptive search and compare held-out orders."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
from train import experiment


@lru_cache(None)
def bound(x):
    """Lower and upper rational bounds for log x, for 1 <= x <= 2."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    assert isinstance(z,F)
    lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(16))
    return lower,lower+2*z**33/(33*(1-z*z))


def ln(n):
    j = n.bit_length()-1
    return [j*a+b for a,b in zip(bound(F(2)),bound(F(n,1<<j)))]


def interval(X,A,D):
    dl,dh = ln(D)
    al,ah = ln(A)
    xl,xh = ln(X)
    bl,bh = bound(F(A,D))
    return dl*al/(bh*xh),dh*ah/(bl*xl)


def direct():
    """Separate small-root sieve with no inverse state or policy."""
    out = []
    for r in range(3,12001,2):
        t = r
        s = 1
        for p in range(3,r+1,2):
            if t == 1:
                break
            if t%p:
                continue
            row = 1
            while t%p == 0:
                t //= p
                row = row*p*p+p+1
            s *= row
        X = r*r
        g = gcd(X,s)
        if s < 2*X and X//g < 2048 and gcd(s//g,X) == 1:
            out.append((X,s//g,X//g))
    return out


def main():
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    known = experiment()
    rows = sorted(t for calls,leaves in known.values() for t in leaves)
    assert len(known)==1023 and len(rows)==38 and rows == direct()
    csv = 'Y,root,A,D\n'+''.join(f'{x},{isqrt(x)},{a},{d}\n' for x,a,d in rows)
    assert csv == Path(__file__).with_name('leaves.csv').read_text()
    for triple in rows:
        lo,hi = interval(*triple)
        if triple == (2379**2,97,61):
            assert F(2607554867,10**9)<lo<hi<F(2607554868,10**9)
        else:
            assert lo > F(18,5)
    print("Inverse enumeration visits",sum(n for n,v in known.values()),
          "denominators",len(known),"leaves",len(rows))
    print("Largest Y",rows[-1],"unique minimum through 2^50", (2379**2,97,61))
    print("All qualifying odd squares through 2^132 have R > 1.")


if __name__ == "__main__":
    main()
