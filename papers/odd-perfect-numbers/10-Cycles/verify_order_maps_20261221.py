"""Order of return maps. Python 3.10 or later, no packages required."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def valuation(n,p):
    v=0
    while n%p==0:
        v+=1
        n//=p
    return v

def sigma(p,a):
    return (p**(a+1)-1)//(p-1)

def edge(ai,p,aj,e):
    # Coefficients at z and z^2 from log derivatives.
    S=sigma(p,aj)
    mu=F(sum(t*p**t for t in range(aj+1)),aj*S)
    var=F(sum(t*t*p**t for t in range(aj+1)),aj*aj*S)-mu**2
    c=F(e,ai)/mu
    d=-var*c*c/(2*mu)
    # Independent computation from binomial expansion in relative base changes.
    # sum p^r (1+V)^r = S (1+Y)^e with V=f*Y+g*Y^2 + O(Y^3).
    s1=sum(t*p**t for t in range(aj+1))
    s2=sum(comb(t,2)*p**t for t in range(aj+1))
    f=F(S*e,s1)
    g=(S*comb(e,2)-s2*f*f)/s1
    assert c==aj*f/ai and d==aj*(f/2+g-f*f/2)/ai**2
    return (c,d)

def join(u,v):  # run u first
    a,b=u
    c,d=v
    return a*c,c*b+d*a*a

def compose(data):
    u=(F(1),F(0))
    for v in data:
        u=join(u,v)
    return u

powers={3:2,13:2,61:2}
total=prod(p**a for p,a in powers.items())
sums={p:sigma(p,a) for p,a in powers.items()}
P={(p,q):F(valuation(sums[q],p),a) for p,a in powers.items() for q in powers}
assert all(sum(P[p,q] for q in powers)<=1 for p in powers)
assert F(prod(sums.values()),total)==F(97,61)
print("m",total,"sigma factors",sums,"abundancy 97/61")

def route(seq):
    return compose(edge(powers[p],q,powers[q],valuation(sums[q],p))
                   for p,q in zip(seq,seq[1:]))

A=(13,3,13)
B=(13,61,13)
blocks=[route(A+B[1:]),route(B+A[1:])]
assert blocks==[join(route(A),route(B)),join(route(B),route(A))]
d,h=blocks[0]
gap=blocks[1][1]-h
assert d==blocks[1][0]==F(5917,69741)
assert gap==F(9779428256,4187737896741)
print("block slope",d,"quadratic gap",gap)
for k in (1,2,4,8,12):
    seen=set()
    scale=d**(k-1)
    base=h*sum(d**i for i in range(k))
    for w in product(range(2),repeat=k):
        s,t=compose(blocks[b] for b in w)
        z=sum(d**i*b for i,b in enumerate(w))
        assert s==d**k and t==scale*(base+gap*z)
        seen.add(t)
    assert len(seen)==2**k
    print("depth",k,"distinct quadratic coefficients",len(seen))

# Enumerate first-repeat rounds. A stopped path contributes nothing.
def rounds(seq,weight):
    i=seq[-1]
    for j in powers:
        if not P[i,j]:
            continue
        w=weight*P[i,j]
        if j in seq:
            yield seq+(j,),w
        else:
            yield from rounds(seq+(j,),w)

for i in powers:
    values=dict(rounds((i,),F(1)))
    a=sum(values.values())
    b=sum(v*v for v in values.values())
    assert b<F(373,625)
    if i==13:
        assert (a,b)==(F(5,8),F(9,64))
    print("root",i,"repeat mass",a,"pair mass",b)
assert sum(F(1,3**t * prod(range(1,t+1))) for t in range(4))>F(25,18)
assert F(18,25)**2+F(7,25)**2==F(373,625)<F(3,5)
# Recheck the repaired central-case size estimate, with no parity filter.
n=0
for p in (3,5,7,11,13,17,19,23,29,31):
    for a in range(1,101):
        for t in range(1,a+1):
            if 4*t>3*a:
                T=p**t
                assert p**(a+1)-1 <= T*T-1 < (T-1)*(2*T-1)
                n+=1
print("central-case checks",n)
print("All assertions passed.")
