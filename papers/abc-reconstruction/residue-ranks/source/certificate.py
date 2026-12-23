"""Lower bounds for weighted rank losses in the first two columns.

Python 3.10+, standard library. Integer arithmetic only. The small example
uses the entire residue construction, the large one only positive controls
below p. Both include their simultaneous negatives by symmetry.
"""
from math import comb
import json

P = 1 << 48
Q = 4096


def primes(limit):
    allowed = [True]*(limit+1)
    for i in range(2,limit+1):
        if allowed[i]:
            yield i
            for j in range(i*i,limit+1,i):
                allowed[j] = False


def mass(n,cut):
    """Floor of P times the probability at each nonnegative endpoint."""
    a = [0]*(cut+1)
    k = n//2
    t = comb(n,k)
    while k >= 0 and n-2*k <= cut:
        a[n-2*k] = t*P >> n
        t = t*k//(n-k+1)
        k -= 1
    return a


def tails(a):
    out = [0]*(2*len(a)+1)
    for i in range(len(a)-2,-1,-1):
        out[i] = out[i+1]+a[i+1]
    return out


def floor_decimal(n,d):
    q = n*10**8//d
    return f"{q//10**8}.{q%10**8:08d}"


def cross_check(b,cut):
    # Pair with b matching and 3b-1 differing slots. The probability of
    # agreeing signs equals Pr(|walk_b| > |walk_(3b-1)|).
    A,B = mass(b,cut),mass(3*b-1,cut)
    T = tails(A)
    low = 4*sum(B[i]*T[i] for i in range(1,cut+1,2))
    omitted = P**2 - (2*sum(A)-A[0])*(2*sum(B)-B[0])
    assert 0 <= omitted and P**2 < 4*low and 2*(low+omitted) < P**2
    return [floor_decimal(low,P**2),floor_decimal(low+omitted,P**2)]


def prefix(X,p,a,cut):
    """For a=k+l, sum nonnegative endpoint differences, indexed by t.
    Only t of parity opposite a is used. Dropping terms beyond the cutoff
    preserves the lower bound, since each exact difference is nonnegative.
    """
    G = [0]*p
    for t in range(a%2+1,p,2):
        c = sum(max(0,X[center-t]-X[center+t]-1)
                for center in range((a+2)*p,cut-t+1,2*p))
        G[t] = c+(G[t-2] if t>=2 else 0)
    return G


def rank_bounds(m,b,cut,limit,simple):
    assert m%2 == 1 and b%2 == 0 and cut%2 == 1 and 2*cut < m
    X = mass(m,cut)
    Y = mass(b,cut)
    out = {}
    if not simple:
        # At p=2, 2R is zero after reduction. Include zero endpoints.
        tails_x = tails(X)
        out[2] = sum(Y[y]*Y[z]*(1+(y>0))*(1+(z>0))*tails_x[y+z]
                     for y in range(0,cut,2) for z in range(0,cut,2))
    maxz = min(cut,limit) if simple else cut
    pairs = [(y,z,Y[y]*Y[z]*(2 if y==z else 4))
             for z in range(2,maxz+1,2) if Y[z]
             for y in range(2,z+1,2) if Y[y]]
    for p in primes(limit):
        if p==2:
            continue
        total = 0
        if simple:
            G = prefix(X,p,0,cut)
            for y,z,w in pairs:
                if z>=p:
                    break
                total += w*(G[min(y+z,2*p-y-z)-1]-(G[z-y-1] if z>y else 0))
        else:
            F = {a:prefix(X,p,a,cut) for a in range(min(p,cut//p))}
            for y,z,w in pairs:
                if z>=p*p:
                    break
                k,v = divmod(z,p)
                l,u = divmod(y,p)
                if k+l not in F:
                    continue
                t0,t1 = abs(u-v)+1,min(u+v,2*p-u-v)-1
                if t1<t0:
                    continue
                G = F[k+l]
                total += w*(G[t1]-(G[t0-2] if t0>=2 else 0))
        if total:
            out[p] = total
    return out


def report(m,b,cut,limit,simple):
    ranks = rank_bounds(m,b,cut,limit,simple)
    ranks.pop(3,None)  # rigidity proof leaves 3 unrestricted
    W = sum(value*((p**Q).bit_length()-1) for p,value in ranks.items())
    D = P**3*Q
    ans = dict(blocks=[m,b,b], length=m+2*b, cutoff=cut,
               prime_limit=limit, prime_excluded=3, primes_used=len(ranks),
               rank_cost_lower_bits=floor_decimal(W,D),
               rank_numerator_sum_weighted=str(W),denominator=str(D))
    if simple:
        assert m==2*b-1 and W>12*D
        # For the mixture the bound is 4.5+log2(6)/2 < 5.8.
        assert 6**5<2**13
        ans["cross_agreement_floors_of_interval_ends"] = cross_check(b,cut)
        ans["half_weight_cost_lower_bits"] = floor_decimal(W,2*D)
    else:
        assert W*100000>541050*D
        # Bound delta < 7/100, then H_2(2 delta) < 3/5.
        X,Y = mass(m,cut),mass(b,cut)
        T = tails(X)
        deficit = 2*sum(Y[y]*Y[z]*(T[abs(y-z)]-T[y+z])
                        for y in range(2,cut,2) for z in range(2,cut,2))
        missing = P**3-2*sum(X)*(2*sum(Y)-Y[0])**2
        assert missing>=0 and 100*(deficit+missing)<7*P**3
        assert 50**50 < 2**30*7**7*43**43
        ans["third_gain_below"] = "0.07"
        ans["budget_below"] = "5.3"
    return ans


if __name__=="__main__":
    print(json.dumps([report(49151,8192,1401,397,False),
                      report(499999,250000,3201,1201,True)],indent=2))
