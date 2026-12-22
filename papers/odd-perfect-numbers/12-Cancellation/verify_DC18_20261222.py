"""DC18 finite checks. Python 3.10+, standard library, assertions enabled."""
from itertools import product
from math import gcd, isqrt, prod
if not __debug__:
    raise RuntimeError("enable assertions")

def v(x,p=2):
    assert x>0
    a=0
    while x%p==0:
        a+=1
        x//=p
    return a

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def G(x,n):
    return (x**n-1)//(x-1)

rows=0
for w in range(3,402,2):
    for a in range(2,102,2):
        m=w**a
        sig=G(w,a+1)
        assert v(m-1)==v(sig-1)+v(w-1)
        assert v(sig-1)==v(w+1)+v(a)-1
        rows+=1
print("Regular rows checked",rows)

# For every tested root, verify parity composition even with mixed exponents.
cases=0
for s in range(1,9):
    M=2**(s+1)
    for mask in product((0,1),repeat=3):
        roots=[1+(2*i+2+bit)*2**s for i,bit in enumerate(mask)]
        for ex in product(range(6),repeat=3):
            value=prod(pow(h,e,M) for h,e in zip(roots,ex))%M
            assert value==1+2**s*(sum(x*y for x,y in zip(mask,ex))%2)
            cases+=1
print("Mixed residual products",cases)

layers=0
for P in (3,7,11,19,23,31,43):
    for i in range(1,33):
        x=1+2*i*P
        s=v(x-1)
        M=P*2**(s+1)
        for j in range(1,10):
            z=pow(x,P**(j-1),M)
            val=sum(pow(z,k,M) for k in range(P))%M
            assert val%P==0 and val//P==1+2**s
            layers+=1
print("Normalized layer residues",layers)

# Use actual integer gcds including a second factor in the length.
cases=0
for P in (3,7,11,19):
    for x in range(1+2*P,200,2*P):
        for k in (1,2):
            for d in (1,3,5):
                if gcd(d,P)>1:continue
                n=P**k*d
                F=[G(x**(P**(j-1)),P)//P for j in range(1,k+1)]
                for z in F:
                    assert gcd(z,G(x,n)//z)==1
                    cases+=1
print("Whole component cuts",cases)
# Dropping the coprimality guard can split a component.
assert G(7,3)//3==19 and v(G(7,57),19)==2
print("Unguarded split: x=7, n=57, normalized first layer 19, total exponent 2")

assert prime(313) and prime(181)
assert G(313,3)//3==181**2
assert v(313-1)==v(181**2-1)==3 and v(G(181,3)-1)==1
assert 181**2%8==17**2%8 and 181**2%16!=17**2%16
print("Actual square layer 313 -> 181^2 fails the depth test")

# Check mixed regular rows with single odd-prime residual on a finite box.
count=0
for r in range(3,150,2):
    if not prime(r): continue
    for w in range(3,150,2):
        if w==r or not prime(w):continue
        for b in range(2,22,2):
            if G(w,b+1)%r:continue
            assert pow(w,(r-1)//(2**v(r-1)),r)==1
            count+=1
assert pow(3,5,11)==1 and G(3,5)==121 and G(11,3)==7*19
print("Odd-order checks",count)
print("PASS. Local identities and examples only.")
