"""Exact checks of local split-return congruences. Python >=3.9, no packages."""
from collections import Counter
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n)+1))


def F(p):
    return p*p+p+1


def geom(z,n):
    return (z**n-1)//(z-1)


def logarithm(z,p):
    return ((pow(z,p-1,p*p)-1)//p)*pow(p-1,-1,p)%p


def lift_r(p,k,q1,r,c,i,j):
    # Solve c*q1^i*r1^j == F(p) (mod p^(k+1)), r1 == r (mod p).
    M = p**(k+1)
    target = F(p)*pow(c*q1**i,-1,M)%M
    if j == 1:
        return target
    r1, w = r%p, p
    inv = pow(j*r**(j-1),-1,p)
    for _ in range(k):
        assert (target-r1**j)%w == 0
        r1 += ((target-r1**j)//w * inv % p)*w
        w *= p
    assert pow(r1,j,M) == target
    return r1


def test(p,q,r,n,m,i,j,k):
    assert len({p,q,r}) == 3 and all(prime(z) for z in (p,q,r))
    c,rem = divmod(F(p),q**i*r**j)
    assert rem == 0 and c%q and c%r and (q-1)%p and (r-1)%p
    assert all(geom(z,h)%p == 0 and geom(z,h)%(p*p)
               for z,h in ((q,n),(r,m)))
    w = p**k
    total = (1-logarithm(c,p))%p
    coeff = 2*i*j*(q-1)*(r-1)*pow(q*r*n*m,-1,p)%p
    b_actual = (2*pow(q,n-1,w)*pow(r,m-1,w)*
                pow(F(p)*(geom(q,n)//p)*(geom(r,m)//p),-1,w))%w
    counts, seen, raw = Counter(), set(), 0
    for t in range(w):
        Q = q%p+p*t
        R = lift_r(p,k,Q,r,c,i,j)
        assert R%p == r%p and 0 < R < w*p and R not in seen
        seen.add(R)
        assert (c*Q**i*R**j-F(p))%(p*w)==0
        A,rem = divmod(geom(Q,n),p)
        E,rem2 = divmod(geom(R,m),p)
        assert rem == rem2 == 0
        x = i*(q-1)*A*pow(n,-1,p)%p
        y = j*(r-1)*E*pow(m,-1,p)%p
        assert (x+y)%p == total
        assert x == i*logarithm(Q,p)%p and y == j*logarithm(R,p)%p
        if not (x*y)%p:
            continue
        raw += 1
        # B stands for an exterior unit, not an assertion of realizability.
        B = 2*pow(Q,n-1,w)*pow(R,m-1,w)*pow(A*E*F(p),-1,w)%w
        assert (B*x*y-coeff)%p == 0
        assert (A*E*F(p)*B-2*Q**(n-1)*R**(m-1))%w == 0
        counts[B] += 1
    assert raw == (p-2+int(total==0))*p**(k-1)
    assert counts[b_actual] > 0
    bound = (2 if k%2 else 1)*p**(k//2)
    assert bound**3*p**k <= raw**3
    for B in range(1,w):
        if B%p == 0:
            continue
        disc = (total*total-4*coeff*pow(B,-1,p))%p
        if disc:
            assert counts[B] == (2 if pow(disc,(p-1)//2,p)==1 else 0)
        else:
            assert counts[B] <= bound
            if k==1:
                assert counts[B]==1
    print("p",p,"k",k,"c",c,"raw",raw,"max fiber",max(counts.values()),
          "bound",bound,"actual B residue",b_actual,"fiber",counts[b_actual],
          "B=1 fiber",counts[1])
    if k==1 and p==281:
        assert (i*logarithm(q,p)%p,j*logarithm(r,p)%p)==(211,71)
        assert coeff==138 and b_actual==174 and counts[1]==0
    return raw


def check_exterior():
    # Test the triple product set modulo each p, then the lifting step
    # for every unit in a sample of compatible residue classes.
    num = 0
    for p in range(5,1001,2):
        if not prime(p):
            continue
        A = {F(x)%p for x in range(1,p)} - {0}
        assert len(A)*2 >= p-1 and 1 in A
        assert sum(A)%p == 3*pow(8,-1,p)%p
        AA = {a*b%p for a in A for b in A}
        assert 2*len(AA) > p-1
        assert all(any(u*pow(a,-1,p)%p in AA for a in A)
                   for u in range(1,p))
        num += 1
    print("triple product sets p from 5 through 1000",num)
    lifts = 0
    for p in (2,3,5,7,11,13,17,19):
        for b in range(1,p**4,p):
            x, w = -1, p
            for _ in range(3):
                assert (F(x)-b)%w == 0
                x += ((F(x)-b)//w % p)*w
                w *= p
            assert (F(x)-b)%w == 0
            lifts += 1
    print("fourth factor lifts tested",lifts)
    a,b,p,q,r = 10133,10223,281,109,727
    assert all(prime(z) for z in (a,b,p,q,r))
    M = p*p*q**6*r**6
    S = F(p)*geom(q,7)*geom(r,7)
    assert (S-2*M)%p**3 != 0
    assert F(a)*F(b)*pow(a*a*b*b,-1,p)%p == 174
    N, T = M*a*a*b*b, S*F(a)*F(b)
    assert T < 2*N and (T-2*N)%p**3 == 0 and (T-2*N)%p**4
    assert all(F(a)*F(b)%z for z in (3,p,q,r))
    print("exterior witness",a,b,"N",N,"sigma(N)",T,
          "v281(sigma(N)-2N)=3")


def main():
    cases = [
        (13,3,61,3,3,1,1,4), (109,3,7,27,27,1,1,2),
        (281,109,727,7,7,1,1,2), (419,13,13537,11,11,1,1,1),
        (653,7,19,163,163,1,2,1), (1667,13,16453,49,49,2,1,1)
    ]
    raw = sum(test(*case[:-1],k) for case in cases
              for k in range(1,case[-1]+1))
    print("total raw pairs checked",raw)
    check_exterior()
    print("PASS")


if __name__=="__main__":
    main()
