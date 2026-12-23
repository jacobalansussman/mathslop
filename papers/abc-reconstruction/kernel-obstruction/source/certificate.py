"""Integer certificate for the 4-row majority counterexample. Python 3.10+.

All logarithms are in bits. There is no floating point or third-party code.
The large witness is evaluated by binomial weights and suffix sums.
"""
from functools import lru_cache
from math import comb
from fractions import Fraction as F
import json

P = 1 << 48          # denominator for the walk probabilities
Q = 4096             # denominator for logarithm bounds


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


@lru_cache(None)
def logfac(stop):
    """Cumulative floors of Q times the base-two logarithms of 1,...,j."""
    g = [0]
    for j in range(1,stop+1):
        g.append(g[-1] + (j**Q).bit_length()-1)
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


def entropy_interval(lo,hi):
    """Bound 5 + h_2(2 delta)/2 using dyadic endpoints below 1/2."""
    K = 1 << 16
    lower = (2*lo*K).__floor__()
    upper = (2*hi*K).__ceil__()
    assert 0<lower<=upper<=K//2
    def h(k,round_up):
        a,b = k,K-k
        A = (a**Q).bit_length()-1
        B = (b**Q).bit_length()-1
        return 16-F(a*A+b*B+K*(not round_up),K*Q)
    return 5+h(lower,False)/2,5+h(upper,True)/2


def report(m,b,c):
    f,g,r,s,d,e = bounds(m,b,c)
    cap_lo,cap_hi = entropy_interval(d,e)
    assert f+r>cap_hi
    if m+b+c==65535:
        assert f>F(11,2)  # The determinant term by itself beats the crude cap.
    def interval(l,h):
        return [decimal(l), decimal(h,True)]
    return dict(n=m+b+c, blocks=[m,b,c],determinant_bits=interval(f,g),
                extra_bits=interval(r,s),third_gain=interval(d,e),
                index_bits_per_dimension=interval(f+r,g+s),
                best_budget_bits_per_dimension=interval(cap_lo,cap_hi),
                gap_lower_bound=decimal(f+r-cap_hi))


if __name__=='__main__':
    results = [report(49151,8192,8192),report(39001,8000,8000)]
    print(json.dumps(results,indent=2))
