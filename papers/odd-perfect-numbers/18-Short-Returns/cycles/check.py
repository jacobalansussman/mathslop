"""Integer and rational controls for the finite-set estimates. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import gcd, prod


def event_checks():
    # Control the gap directly at every partially rounded product.
    bases = (3, 5, 7, 11, 13, 19, 31, 43)
    records = events = 0
    for k in range(1, 5):
        for ps in combinations(bases, k):
            for exps in product((1, 2, 4, 10), repeat=k):
                pp = [p**a for p, a in zip(ps, exps)]
                g = [(p*w-1)//(p-1) for p,w in zip(ps, pp)]
                Y = prod(pp)
                I = F(prod(g),Y)
                if I >= 2:
                    continue
                D = I.denominator
                bounds = sorted([(p,i,False) for i,p in enumerate(ps)]
                                + [(p*w,i,True) for i,(p,w) in enumerate(zip(ps,pp))])
                Q = F(1)
                den = 1
                budget = D*3*k
                for t,i,close in bounds:
                    p = ps[i]
                    assert I != Q
                    assert abs(I-Q)*D*den >= 1
                    assert abs(I-Q)*t <= k*max(I,Q)
                    assert t <= 3*k*D*den <= budget
                    if close:
                        Q *= F(g[i]*(p-1),pp[i]*p)
                        den = den//(p-1)*pp[i]
                        budget = budget//p*pp[i]
                    else:
                        Q *= F(p,p-1)
                        den *= p-1
                        budget *= p
                    events += 1
                assert Q == I and den == Y
                assert min(pp) <= (3*k*D)**(2**k-1)
                assert Y <= (3*k*D)**(4**k-k*2**k-1)
                records += 1
    return records,events


def schedules():
    # Search every event order, every choice of active label at closing
    # and both endpoints of the price interval at each opening. No
    # assumption that opening costs appear in sorted order.
    counts = []
    for k in range(1,6):
        best = 0
        count = 0
        def branch(unopened,U,active):
            nonlocal best,count
            if not active and not unopened:
                best = max(best,U)
                count += 1
            if unopened:
                for price in (0,U):
                    branch(unopened-1,U+price,active+(price,))
            for i,price in enumerate(active):
                if price <= U:
                    branch(unopened,2*U-2*price,active[:i]+active[i+1:])
        branch(k,1,())
        assert best == 4**k-k*2**k
        counts.append(count)
    return counts


def solve(a):
    # Rational Gaussian elimination of a square system with augmented column.
    a = [list(map(F,row)) for row in a]
    for j in range(len(a)):
        k = next(k for k in range(j,len(a)) if a[k][j])
        a[j],a[k] = a[k],a[j]
        a[j] = [x/a[j][j] for x in a[j]]
        for k in range(len(a)):
            if k != j:
                a[k] = [x-a[k][j]*y for x,y in zip(a[k],a[j])]
    return [row[-1] for row in a]


def controls():
    # Synthetic directed integer weights. Column minus row is nonnegative
    # except at 0, total positive drift B=1, and every cut weighs >=2.
    cuts = tours = 0
    for n,seed in product(range(3,8), range(1,6)):
        M = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            M[i][j] = M[j][i] = 2+(i*5+j*seed)%7
        for i in range(n):
            M[i][(i+1)%n] += 3*seed
        M[0][-1] += 1
        h = list(map(sum,M))
        B = 1
        P = [[F(x,w) for x in row] for row,w in zip(M,h)]
        pi = solve([[int(i==j)-P[j][i] for j in range(n)]+[0]
                    for i in range(n-1)]+[[1]*(n+1)])
        assert all(x>0 for x in pi)
        for k in range(1,n):
            for S in combinations(range(n),k):
                J = sum(M[i][j] for i in S for j in range(n) if j not in S)
                t = solve([[int(i==j)-P[i][j] for j in S]+[1] for i in S])
                time = dict(zip(S,t))
                ordered = sorted(S,key=time.get,reverse=True)
                flow = sum(pi[i]*P[i][j] for i in range(n) if i not in S for j in S)
                assert sum(pi[i] for i in S) == sum(
                    pi[i]*P[i][j]*time[j] for i in range(n) if i not in S for j in S)
                assert sum(pi[i] for i in S) <= max(t)*flow
                for size in range(1,k+1):
                    R = ordered[:size]
                    W = sum(M[i][j] for i in R for j in range(n) if j not in R)
                    tj = time[R[-1]]
                    after = time[ordered[size]] if size<k else 0
                    assert W*(tj-after)<=sum(h[i] for i in R)+B*(max(t)-tj)
                    cuts += 1
                if k<2: continue
                low = min(S,key=h.__getitem__)
                for tail in permutations(i for i in S if i!=low):
                    v = (low,)+tail
                    r = [P[i][j] for i,j in zip(v,v[1:]+v[:1])]
                    u = prod(r)
                    cost = sum(h[i]*(1-x) for i,x in zip(v,r))
                    assert J <= cost <= (h[low]+B)*(1/u-1)
                    tours += 1
    return cuts,tours


def actual_cycles():
    # Search real two-way edges, only requiring the local multiplicities.
    hits = 0
    for p,q in combinations((3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,73),2):
        for a,b in product(range(1,15), repeat=2):
            if a%2 and b%2: continue
            if (a%2 and (a%4!=1 or p%4!=1)) or (b%2 and (b%4!=1 or q%4!=1)):continue
            X,Y=p**a,q**b
            s=(p*X-1)//(p-1)
            t=(q*Y-1)//(q-1)
            if s%q or t%p or not s%(Y*q) or not t%(X*p):continue
            D=(X//gcd(t,X))*(Y//gcd(s,Y))
            assert min(p*X,q*Y) <= 2*D*p*q
            if a==1:assert min(X,q*Y) <= 2*D*q
            if b==1:assert min(p*X,Y) <= 2*D*p
            hits+=1
    assert hits>0
    return hits


if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without optimization")
    print("Odd subproducts and rounding events",*event_checks())
    print("Event orders with endpoint choices",*schedules())
    print("Synthetic time cuts and cycle controls",*controls())
    print("Actual reciprocal pairs with admissible local multiplicities",actual_cycles())
