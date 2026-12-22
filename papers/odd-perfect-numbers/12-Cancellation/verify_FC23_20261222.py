"""FC23 consistency checks. Standard library, Python 3.10+, assertions on."""
from math import isqrt, gcd

if not __debug__:
    raise RuntimeError("enable assertions")

def G(x,n):
    return (x**n-1)//(x-1)

def v2(x):
    assert x>0
    return (x&-x).bit_length()-1

def prime(x):
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))

def T(x):
    assert x%3==1
    return G(x,3)//3

def run():
    F=[3,5,17,257,65537]
    assert all(prime(f) and (f-1)&(f-2)==0 for f in F)
    starts=hits=steps=0
    for f in F:
        for m in range(3,132,2):
            r=G(f,m)
            assert r%3==1 and v2(r-1)==v2(m-1)+v2(f+1)-1
            assert gcd(r,3*5*17*257*65537)==1
            starts+=1
            if f==3:
                b=T(r)
                assert 4*b-1==3**(2*m-1)
                assert isqrt(b)**2<b
                assert b%3==1
            x=r
            for depth in range(5):
                assert x%3==1 and v2(x-1)==v2(r-1)
                for g in F:
                    if (x-1)%(2*(g-1))==0:
                        assert (m-1)%(g-1)==0
                        assert x%g==1
                        hits+=1
                y=T(x)
                assert 3*(y-1)==(x-1)*(x+2)
                assert y>x
                x=y
                steps+=1
    print("Fermat starts",starts,"steps",steps,"guarded residues",hits)
    # Check primitive supports and exact multiplicities in small prime rows.
    tested=0
    for p in range(3,102,2):
        if not prime(p):
            continue
        for l in (3,5,7,11,13):
            a=G(p,l)
            if a>10**9:
                continue
            active=[]
            for z in range(3,isqrt(a)+1,2):
                if a%z:
                    continue
                e=0
                while a%z==0:
                    e+=1
                    a//=z
                active.append((z,e))
            if a>1:
                active.append((a,1))
            assert any(z!=l for z,e in active)
            for z,e in active:
                if z==l:
                    assert e==1 and p%l==1
                else:
                    assert pow(p,l,z)==1 and p%z!=1 and (z-1)%l==0
                if p in F:
                    assert z not in F
            tested+=1
    print("prime-length factorizations",tested)
    assert G(3,5)==11**2 and G(11,3)==7*19
    assert T(313)==181**2  # A square is possible without the incoming row.
    assert G(3,3)==13 and T(13)==61 and T(61)==1261==13*97
    print("standalone square and two-step controls passed")

if __name__=="__main__":
    run()
