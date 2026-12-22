"""JR17. Run with Python 3.10+ and assertions enabled. Standard library only."""
from itertools import combinations, product
from math import isqrt, gcd
from fractions import Fraction
if not __debug__:
    raise RuntimeError("enable assertions")

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

# Each edge equates two signs. Check connectivity for every nontrivial cut.
for p in [5,7,11,13,17,19,23]:
    d = (p-1)//2
    def ix(i):
        return min(i%p, -i%p)-1
    for mask in range(1, 2**d-1):
        labels = list(range(d))
        for i,j in combinations(range(1,d+1),2):
            if ((mask>>(i-1))^(mask>>(j-1))) & 1:
                x,y = labels[ix(j+i)],labels[ix(j-i)]
                labels = [x if a==y else a for a in labels]
        assert len(set(labels))==1
    print("p",p,"connected cuts",2**d-2)

# Quartic recurrence in additive exponents modulo four, normalized h_1=0.
def E(k):
    return k*(k-1)//2
for sign in [0,2]:
    solutions = []
    for d in range(4):
        h = [None,0,d]
        for j in range(2,10):
            h.append((2*h[j]-h[j-1]+sign)%4)
        if all(h[11-i]==(sign+h[i])%4 for i in range(1,11)):
            solutions.append(h[1:])
    assert solutions==[[sign*E(i)%4 for i in range(1,11)]]
    masks = {tuple(sign*(E((k*s)%11)-E(s))%4 for k in range(2,6))
             for s in range(1,11)}
    assert len(masks)==(1 if sign==0 else 5)
    print("epsilon",1-sign,"masks",sorted(masks))
print("quartic candidate density",Fraction(1+5,20*2*4**4))

def sine_row(l,z):
    assert prime(l) and pow(z,44,l)==1 and pow(z,22,l)!=1 and pow(z,4,l)!=1
    vals = [(pow(z,11-2*j,l)+pow(z,2*j-11,l))*pow(2,-1,l)%l for j in range(1,6)]
    assert all(vals)
    return tuple(int(pow(x,(l-1)//2,l)!=1) for x in vals)

assert 5281%2640==1
rows = {sine_row(5281,pow(1623,j,5281)) for j in range(1,44) if gcd(j,44)==1}
assert rows=={tuple(int(j==k) for j in range(5)) for k in range(5)}
assert sine_row(739201,309191)==(0,)*5
print("sine independence witness at 5281",sorted(rows))

# Test full local pair constraints at a single prime. No global lift asserted.
l,t = 419189,87104
assert prime(l) and l%44==1 and t!=1 and pow(t,11,l)==1
eps = pow(-1,(l-1)//4,l)
for k in range(1,11):
    L = (1-pow(t,k,l))*pow(1-t,-1,l)%l
    assert pow(L,(l-1)//4,l)==pow(eps,E(k),l)
D = [0,119199,102839,143526,70042]
a,b = (t-1)*pow(2,-1,l)%l,(t+1)*pow(2,-1,l)%l
for j,w in enumerate(D,1):
    r = (pow(t,j,l)+pow(t,-j,l))%l
    assert (w*w-b*b-a*a*(2+r)*pow(2-r,-1,l))%l==0
    assert (w*w*(1-pow(t,j,l))*(1-pow(t,-j,l))-
            (1-pow(t,1+j,l))*(1-pow(t,1-j,l)))%l==0
for u,v in combinations(D+[b],2):
    assert pow((u+v)*pow(2,-1,l),(l-1)//2,l)==1
print("local witness",l,t,D,b,"all 15 pair tests pass")
print("PASS. No global solution or nonexistence result inferred.")
