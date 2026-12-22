"""Exact finite checks of the shared-seed law, a parity triple and deterministic pruning."""
from fractions import Fraction as F
import itertools as it
from math import prod
import random,json
import sympy as sp

def rank(columns):
    piv={}
    for x in columns:
        while x:
            j=x.bit_length()
            if j not in piv:
                piv[j]=x
                break
            x^=piv[j]
    return len(piv)
def frontier(columns):
    d=rank(columns)
    tops=[0]*(d+1)
    for mask in range(1<<len(columns)):
        r=rank([a for i,a in enumerate(columns) if mask>>i&1])
        tops[r]=max(tops[r],mask.bit_count())
    hull=[]
    def slope(a,b):return F(b[1]-a[1],b[0]-a[0])
    for xy in enumerate(tops):
        while len(hull)>1 and slope(hull[-2],hull[-1])<=slope(hull[-1],xy):hull.pop()
        hull.append(xy)
    return hull
def seed():
    checks=0
    for d in range(1,6):
        for repeats in range(1,6):
            for s in range(d+1):
                for x in range(1<<d):
                    val=sum(F(1,2**(repeats*(d-s))) for seed in range(1<<s) if seed==x%(1<<s))/(1<<s)
                    assert val==F(1,2**(repeats*d-(repeats-1)*s))
                    checks+=1
    return checks
def triangle():
    root=sp.sqrt(3)
    p=(3-root)/2
    a=sp.expand((1-p)**3); b=sp.expand((1-p)*p**2)
    w=sp.simplify((b-a)/(1+b-a))
    assert sp.simplify(w+(1-w)*a-(1-root/2))==0
    assert sp.simplify((1-w)*b-(1-root/2))==0
    B,C=sp.symbols('B C')
    assert sp.expand(4*B*(B+2*C)-3*(B+C)**2-(B-C)*(B+3*C))==0
    checked=0
    for ps in it.product([F(j,8) for j in range(9)],repeat=3):
        a,b,c,d=sorted((prod(p if x else 1-p for x,p in zip(bits,ps)) for bits in it.product([0,1],repeat=3) if sum(bits)%2==0),reverse=True)
        assert (1-a-b-c-d)**2>=3*(b+c)**2
        checked+=1
    return {'seed_weight':str(w),'success':'1-sqrt(3)/2','rational_grid':checked}
def dag():
    # Horizon 3. At each level there are two states. Only terminal state zero accepts.
    # All probabilities are fractions with denominator four before composing.
    opt=0
    for rates in it.product(range(5),repeat=5):
        def evolve(m,p,q):
            good=(m[0]*p+m[1]*q)/4
            return [good,sum(m)-good]
        def apply(tau=F(0),mask=(3,3)):
            mass=[F(1),F(0)]
            for j,(p,q) in enumerate([(rates[0],0),rates[1:3],rates[3:]]):
                nxt=evolve(mass,p,q)
                mass=[x if x>=tau and (j==2 or mask[j]>>i&1) else F(0) for i,x in enumerate(nxt)]
            return mass[0]
        cert=max(apply(mask=(a,b))/(2+a.bit_count()+b.bit_count()) for a in (1,2,3) for b in (1,2,3))
        lo,hi=0,65
        while hi-lo>1:
            mid=(hi+lo)//2
            if apply(F(mid,64)):lo=mid
            else:hi=mid
        sigma=F(lo,64)
        assert cert<=sigma and sigma*sigma<=4*cert
        opt+=1
    return opt
if __name__=='__main__':
    hull=frontier([1,1,1,2,4,6])
    assert hull==[(0,0),(1,3),(3,6)]
    print(json.dumps({'blind_seed_trials':seed(),'triangle':triangle(),'hull':hull,
                      'layered_systems':dag()},indent=2))
