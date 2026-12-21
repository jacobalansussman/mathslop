"""Python 3.9+. No external packages. Run with assertions enabled."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions required")

def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))

def B(p):
    return p*p + p + 1

def up(a, b):
    return (a+b-1)//b

chain = [7, 19, 127, 5419, 31, 331, 7]
assert all(prime(p) and p%4==3 for p in chain)
assert all(B(p)%r==0 for p,r in zip(chain,chain[1:]))
assert all(prime(p) for p in [1009, 37, 9181, 67])
assert B(5419)%1009==0 and (1009+1)%10==0
assert B(3)*B(5)*B(7) > 2*(3*5*7)**2
assert B(1009)%(37*9181)==0 and B(9181)%49==0
assert B(37)%(7*67)==0 and B(67)%49==0

S = 10**14
M, Y, Z = 10**6, 10**11, 140*10**12
K = 10**12
# These two upper sums are computed separately in check_paths_20261221_0200.cpp.
small = 3530000414996
middle = 7654833425395
U = 10**13
n = isqrt(Z)//8
prime_mask = bytearray([1])*(n+1)
f = [U]*(n+1)
f[0] = 0
for p in range(2,n+1):
    if not prime_mask[p]:
        continue
    rho = 3 if p%3==1 else 1
    for j in range(p,n+1,p):
        prime_mask[j] = 0
        f[j] = f[j]*rho//(p-rho)
    for j in range(p*p,n+1,p*p):
        f[j] = 0
for j in range(1,n+1):
    f[j] += f[j-1]

x, steps, integral = Y, 0, 0
while x < Z:
    y = min(Z,x+x//1000)
    u = isqrt(x)//8
    assert 1 <= u <= n < Y
    cap = 3*u + up((y-Y+2*u*u)*382*U,380*f[u])
    integral += up(cap*(y-x)*S,x*y)
    x = y
    steps += 1

# Exact endpoint, large special prime and log corrections.
end = Q(2*K+40,Z) + 4*Q(1,19)**21*Q(19,18)
total = Q(small+middle+integral,S) + Q(1,M) + Q(1,Y) + end
lower = sum(Q(1,j*4**j) for j in range(1,11))
print("n, scaled G lower bound at n, intervals",n,f[n],steps)
print("integral upper units",integral)
print("total upper units",up(total.numerator*S,total.denominator))
print("log(4/3) lower units",int(lower*S))
assert total < lower

# Exponent-25 consequence. For e>=20, (e+1) <= (5/4)^e by induction.
assert Q(5,4)**20 >= 21 and Q(22,21)<Q(5,4)
assert Q(5,4)**25 < 383 and 383 < 21**25
assert 2*K > 2*3**25 and (Q(3,2)*21)**25 < 10**40
assert 2**10 > 1000 and K%10==0
print("denominator exponent 25, power of ten",3*(K//10)-40)

# Independent checks for the four partial lists in Gemini's 02:09 UTC handoff.
def geom(p,d):
    return (p**d-1)//(p-1)

def order(p,r):
    return next(i for i in range(1,r) if pow(p,i,r)==1)

J = [7,13,17,19,31,67,79,307]
assert all(prime(p) for p in J)
assert [p for p in J if p%12==1] == [13]
assert [order(p,191) for p in J] == [10,95,95,190,38,95,95,190]
assert [order(p,5) for p in J] == [4,4,4,2,1,4,2,4]
assert [order(p,11) for p in J] == [10,10,10,10,5,1,10,2]
assert geom(13,5)==30941 and geom(79,5)==39449441
for p,r,s in [(13,12865927,9468940004449),(17,229,291973723),
              (79,200413027,1284297400723)]:
    assert r!=s and geom(p,19)%(r*s)==0
    assert all(prime(t) and t%3==1 and t not in J for t in (r,s))
assert geom(67,5)==761*26881 and B(761)==579883
assert all(prime(t) for t in [191,761,26881,579883,30941,39449441,17351,
                               1063,21787,4951,157,433,69617111,7669,89,8011,61])
assert all(t%3==1 for t in [26881,579883,1063,21787,4951,157,433,7669,8011,61])
assert geom(31,5)==5*11*17351 and B(17351)%(1063*21787)==0
t = 1648012040336791
assert geom(17351,5)==55*t and t%3==1 and prime(t)
assert geom(31,25)%4951==0 and geom(31,5)%25!=0
assert B(30941)%(157*433)==0 and geom(30941,5)%69617111==0
assert B(69617111)%7669==0
assert geom(67,11)%89==0 and B(89)==8011 and geom(8011,5)%61==0
assert all(p%12!=1 for p in (89,8011,17351,30941))
assert 89%5==4 and all(p%5==1 for p in (8011,17351,30941))
print("four-list local checks passed")
