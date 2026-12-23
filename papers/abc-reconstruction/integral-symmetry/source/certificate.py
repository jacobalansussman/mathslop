"""Integer bounds for the orbit obstruction. Python 3.10+, standard library.

Adapts the suffix sums in MathSlop's kernel-obstruction/source/certificate.py
to a one-row last column. Series intervals replace large integer powers.
All comparisons use integers and rational arithmetic.
"""
from functools import lru_cache
from math import comb
from fractions import Fraction as F
import json

P = 1 << 80          # denominator for the walk probabilities
Q = 1 << 32             # denominator for logarithm bounds


@lru_cache(None)
def walk(n, stop):
    """Positive and zero walk endpoints, rounded down at denominator P."""
    out = [0]*(stop+1)
    k = n//2
    v = comb(n,k)
    while k >= 0 and n-2*k <= stop:
        out[n-2*k] = (v*P) >> n
        v = v*k//(n-k+1)
        k -= 1
    return out


def ln_ratio(a,b):
    """Bounds on ln(a/b), b <= a <= 2b. Twice the atanh series."""
    assert b <= a <= 2*b
    n = 16
    t = F(a-b,a+b)
    low = 2*sum(t**k/k for k in range(1,2*n,2))
    return low,low+F(3,3**(2*n+1))


ln2lo,ln2hi = ln_ratio(2,1)


def floor_log(j):
    r = j.bit_length()-1
    if j==1<<r:
        return Q*r
    lo,hi = ln_ratio(j,1<<r)
    z = (Q*lo/ln2hi).__floor__()
    assert Q*hi/ln2lo < z+1
    return Q*r+z


@lru_cache(None)
def logfac(stop):
    """Cumulative floors of Q times the base-two logarithms of 1,...,j."""
    g = [0]
    for j in range(1,stop+1):
        g.append(g[-1] + floor_log(j))
    return g


def decimal(q, upper=False):
    v = q.numerator*10**8
    a = -((-v)//q.denominator) if upper else v//q.denominator
    return f"{a//10**8}.{a%10**8:08d}"


def bounds(m,b,c,cutoff=1401):
    """m odd, b,c even. Truncate to x <= cutoff for odd x.

    For t even maintain C[j] = sum_{x>t} p_x g[(x-1)/2+j].
    Only |j| <= t/2 is accessed. Earlier updates cover every accessed entry.
    """
    assert min(m,b,c)>0 and m%2==1 and b%2==c%2==0
    assert cutoff%2==1
    X,Y,Z = (walk(n,cutoff) for n in (m,b,c))
    g = logfac(cutoff)
    a = cutoff//2
    C = [0]*(2*a+1)
    low = high = sx = 0
    for t in range(cutoff-1,-1,-2):
        x=t+1
        k=t//2
        sx += X[x]
        if X[x]:
            for j in range(-k,k+1):
                C[a+j] += X[x]*g[k+j]
        both = C[a+k]+C[a-k]
        for y in range(2,t,2):
            z=t-y
            r=Y[y]*Z[z]
            if not r:
                continue
            u=(y-z)//2
            est = both-C[a+u]-C[a-u]
            # The two increments of log factorial each have length min(y,z).
            err = min(y,z)*sx
            low += r*max(0,est-err)
            high += r*(est+err)
    det_lo = F(2*low,Q*P**3)
    det_hi = F(2*high,Q*P**3)
    # The signed walks rounded down are subprobabilities. Missing mass
    # includes the tails and all rounding of the probabilities.
    mass = 1
    for walk_table in (X,Y,Z):
        mass *= 2*sum(walk_table)-walk_table[0]
    missing = 1-F(mass,P**3)
    assert 0<=missing<1
    # The per-endpoint log ratio is at most log_2 binom(y+z,y)<=y+z
    # because it decreases with x, starting at x=y+z+1.
    det_hi += (b+c)*missing

    # q = Pr(X>|Y|+|Z|), delta = Pr(|Y+Z| < X <= |Y|+|Z|).
    # The first gives the contribution of the factor 2 in the involution.
    # The second is the last column's normalized rank increment.
    tails = [0]*(2*cutoff+3)
    for j in range(cutoff-1,-1,-1):
        tails[j] = tails[j+1]+X[j+1]
    rank = deficit = 0
    for y,py in enumerate(Y):
        if not py:
            continue
        for z,pz in enumerate(Z):
            if not pz:
                continue
            rank += (1+(y>0))*(1+(z>0))*py*pz*tails[y+z]
            if y and z:
                deficit += 2*py*pz*(tails[abs(y-z)]-tails[y+z])
    rank = F(rank,P**3)
    deficit = F(deficit,P**3)
    return det_lo,det_hi,rank,rank+missing,deficit,deficit+missing


def half_entropy_max(k,precision):
    # Upper bound on the binary entropy of k / 2**precision.
    N = 1 << precision
    assert 0 < k <= N//2
    return precision-F(k*floor_log(k)+(N-k)*floor_log(N-k),N*Q)


def certificate():
    m,b,c = 39327,7120,7120
    lo,hi,r,r1,d,d1 = bounds(m,b,c)
    N = 1 << 28
    k = (2*d1*N).__ceil__()
    j = ((F(1,2)-d)*N).__ceil__()
    budget = 4 + half_entropy_max(k,28)/2 + half_entropy_max(j,28)
    assert lo+r>budget
    return dict(n=m+b+c,blocks=[m,b,c],probability_bits=80,logarithm_bits=32,
                index_bits=[decimal(lo+r),decimal(hi+r1,True)],
                delta=[decimal(d),decimal(d1,True)],
                budget_upper=decimal(budget,True),
                excess_lower=decimal(lo+r-budget),
                excess_lower_exact=str(lo+r-budget))


if __name__=="__main__":
    print(json.dumps(certificate(),indent=2))
