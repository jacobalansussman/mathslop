"""Active interaction discovery. The learner sees n and a scalar loss callback.
All learning/decoding and optimality certificates use rational arithmetic.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import comb
import sympy as sp

def require(test):
    if not test:raise ArithmeticError("failed certificate or promise")
def scale(k):
    d=k-k%2
    return 64 if k==3 else 4*(4*k)**d
def power(k):return 2*(k-k%2)
def scale_rows(n,loss):
    # z=alpha*1, t=0.  The ratio is 2**p before the bounded errors.
    big=loss([F(1,2)]*n,0)-1; small=loss([F(1,4)]*n,0)-1
    require(small>0)
    p=4
    while big>2**(p+1)*small:p+=4
    d=p//2
    check=loss([0]*n,F(1,2))-(1-F(1,2)**p)**2
    if d==2:return 3
    return d if 2*check*2**p<n*(scale(d)+scale(d+1)) else d+1

def calibrations(k,bank=None):
    # Clean one-row inputs with h selected slots. Baseline already subtracted.
    p=power(k)
    if bank is None:bank=range(p+1)
    # Integer version of the sensor matrix, scaled by p^p / C_k.
    return sp.Matrix([[(k*p//2-j*h)**p for j in bank] for h in range(k+1)])

def rational(x):
    a,b=sp.fraction(x)
    return F(int(a),int(b))

def fit(A,target):
    """Minimize sum |weights| for A weights=target. Exact primal simplex.
    Learns from the columns of measurements and targets, without live tasks.
    """
    r,w=A.shape
    B=list(A.rref()[1]); require(len(B)==r)
    M=A.row_join(-A)
    b=sp.Matrix(target)
    inv=M[:,B].inv()
    for i,a in enumerate(inv*b):
        if a<0:B[i]+=w
    it=0
    while True:
        inv=M[:,B].inv()
        coeff=inv*b
        require(min(coeff)>=0)
        dual=sp.ones(1,r)*inv
        vals=dual*M
        entering=next((j for j,v in enumerate(vals) if v>1),None)
        if entering is None:break
        u=inv*M[:,entering]
        leave=min((coeff[i]/u[i],B[i],i) for i in range(r) if u[i]>0)[-1]
        B[leave]=entering
        it+=1
    out=sp.zeros(w,1)
    for i,j in enumerate(B):out[j%w]+=coeff[i] if j<w else -coeff[i]
    require(A*out==b)
    require(max(map(abs,dual*A))<=1 and sum(map(abs,out))==(dual*b)[0])
    return list(map(rational,out)),list(map(rational,dual)),it

@lru_cache(None)
def train(k):
    p=power(k)
    coeff,dual,it=fit(calibrations(k),[0]*k+[1])
    scale_factor=F(p**p,scale(k))
    head={j:a*scale_factor for j,a in enumerate(coeff) if a}
    certificate=[a*scale_factor for a in dual]
    require(len(head)<=k+1 and sum(map(abs,head.values()))==certificate[k])
    return head,certificate,it

def discover(n,loss):
    """No edge list, hidden row count, or arity supplied."""
    k=scale_rows(n,loss)
    p=power(k);C=scale(k)
    head,certificate,_=train(k)
    require(certificate[-1]<512)
    cache={}; measurements={}; recovered=Counter()
    def inside(S):
        S=frozenset(S)
        if not S:return 0
        if S not in cache:
            total=0
            for j,a in head.items():
                key=S if j else frozenset()
                if (key,j) not in measurements:
                    off=F(-1,2);on=off+F(j,p)
                    z=[on if i in S else off for i in range(n)]
                    measurements[key,j]=loss(z,0)-1-C*(len(S)*on**p+(n-len(S))*off**p)
                total+=a*measurements[key,j]
            cache[S]=round(total)
        count=cache[S]-sum(v for T,v in recovered.items() if T.issubset(S))
        require(count>=0)
        return count
    all_indices=list(range(n))
    m=inside(all_indices)
    remaining=m
    while remaining:
        fixed=[]; free=all_indices; w=0
        while not w:
            lo,hi=0,len(free)
            require(hi>0)
            # Start at the positive end and double the backward distance.
            length=hi
            jump=1
            while True:
                lo=max(0,length-jump)
                if not lo or not inside(fixed+free[:lo]):break
                hi=lo
                jump*=2
            while hi-lo>1:
                mid=(lo+hi)//2
                if inside(fixed+free[:mid]):hi=mid
                else:lo=mid
            fixed.append(free[hi-1])
            free=free[:hi-1]
            w=inside(fixed)
            require(len(fixed)<=k)
        recovered[frozenset(fixed)]=w
        remaining-=w
        require(remaining>=0)
    return recovered,dict(k=k,m=m,count_requests=len(cache),probes=3+len(measurements))
