"""ES20, standard library. Finite consistency checks, no OPN search."""
from math import gcd, isqrt
if not __debug__:
    raise RuntimeError("Enable assertions")

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def kernel(n):
    assert n>0
    ans=1
    d=3
    assert n%2==1
    while d*d<=n:
        v=0
        while n%d==0:
            n//=d
            v+=1
        if v%2:
            ans*=d
        d+=2
    return ans*n

def row(q,m):
    a=sum(q**j for j in range(m))
    b=(q**m+1)//2
    assert gcd(a,b)==1 and a*b*2==sum(q**j for j in range(2*m))
    assert a%4==m%4 and b%4==((q+1)//2)%4
    return a,b

assert sum(3**j for j in range(5))==11**2
assert 23**3+1==2*78**2 and 11**2+11+1==7*19
total=both=large=0
for q in range(5,502,4):
    if not prime(q):
        continue
    for m in range(3,20,2):
        a,b=row(q,m)
        assert isqrt(a)**2<a and isqrt(b)**2<b
        total+=1
        if a*b>10**12:
            continue
        large+=1
        r,t=kernel(a),kernel(b)
        if not (prime(r) and prime(t)):
            continue
        assert r!=t and pow(q,m,r)==1 and pow(q,m,t)==t-1
        if q%8==5:
            assert t%4==3 and pow(t,(q-1)//2,q)==q-1
            if m%4==3 and pow(t,(r-1)//2,r)==1:
                assert r%4==3 and pow(r,(t-1)//2,t)==t-1
                both+=1

print("Euler rows tested",total,"small product kernel checks",large)
print("two 3 mod 4 targets passing t quadratic residue modulo r",both)
assert row(5,3)==(31,63)
# t=7 cannot send to q=5. The forward direction to r=31 is possible.
assert pow(7,2,5)==4 and pow(7,15,31)==1 and pow(31,3,7)==6
assert sum(7**j for j in range(15))%31==0
assert sum(31**j for j in range(5))%5==0
assert 5**5+5**4+5**3+5**2+5+1==2*31*7*3**2
assert 1+3+9==13 and 13 not in (5,7,31)
print("PASS. No forest existence, external theorems or general proof checked.")
