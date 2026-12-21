"""Certify the two examples in Odd-perfect-core-counterexamples.md.

Run with Python 3.9+ and assertions enabled. Only the standard library is used.
"""
from math import gcd, isqrt, prod
from fractions import Fraction

SMALL = (3, 7, 13, 31, 61, 331, 5233)
LARGE = (
    7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 109, 127, 139, 151,
    163, 181, 211, 229, 283, 307, 331, 373, 397, 409, 433, 487, 499,
    571, 631, 937, 1009, 1069, 1087, 1093, 1297, 1693, 1699, 1879,
    2389, 2467, 2473, 2683, 2803, 3361, 3373, 3733, 4027, 5233,
    5419, 5431, 7489, 8089, 10159, 11317, 17539, 18439, 18523,
    25621, 39439, 42073, 51613, 55897, 80167, 109537, 158791, 288877,
    292969, 306517, 338389, 398581, 663763, 1177507, 2619871,
    2701483, 10074277, 14649241, 31071787, 32668561, 42695269,
    138700669, 2309087647
)

def sigma_square(s):
    return prod(t*t + t + 1 for t in s)

def peel(s):
    z = sigma_square(s)
    return tuple(p for p in s if z % (p*p) == 0)

def certify(s, expected):
    assert s == tuple(sorted(set(s)))
    for p in s:
        assert p >= 3 and p % 2
        assert all(p % d for d in range(3, isqrt(p)+1, 2))
    root = prod(s)
    m, z = root**2, sigma_square(s)
    assert m < z < 2*m and z % 2
    D = m // gcd(m,z)
    Q0 = prod(p for p in s if z % p)
    K = peel(s)
    T = peel(K)
    R = prod(T)
    assert Q0 == 1 and D == root // prod(K)
    assert R == expected and R > Q0**3
    assert root < D**3
    print("support size",len(s),"digits of m",len(str(m)))
    print("K0",K,"K1",T,"R",R,"Q0",Q0)
    print("D",D)
    print("floor(10^6 sigma/m)",10**6*z//m)
    exponent = -len(str(D**3//root))
    assert root*10**(-exponent) > D**3 > root*10**(-exponent-1)
    print("floor(log10(root/D^3))", exponent)
    F = Fraction(root,D**3)
    assert F == Fraction(prod(K),Q0**5 * (D//Q0**2)**2)
    boundary = set(s)-set(K)
    A, C = prod(K)**2, prod(boundary)**2
    DA = A//gcd(A,sigma_square(K))
    L, rem = divmod(sigma_square(boundary),DA)
    Z = prod(p for p in K if sigma_square(K)%p)
    b = sum(p%3==1 for p in boundary)
    assert rem == 0 and L%3**max(0,b-1) == 0
    assert F == Fraction(sigma_square(boundary)*R,C*L*Z*Q0**3)
    print("Z",Z,"digits of L",len(str(L)),"b",b)
    assert 2*R < Z*Q0**3*3**max(0,b-1)
    sizes = []
    while K:
        sizes.append(len(K))
        J = peel(K)
        assert len(J) < len(K)
        K = J
    print("peeling sizes",sizes)
    return R, sizes

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    certify(SMALL,3)
    R, sizes = certify(LARGE,6109043409398293)
    assert R > 5*10**15 and len(sizes)>2
