"""Independent finite checks of the residue argument. Standard library."""
from math import comb
from itertools import product
import json
from certificate import prefix


def rank(matrix,p):
    pivots = {}
    for row in matrix:
        r = list(row)
        for j in range(len(r)):
            if r[j]%p==0:
                continue
            if j not in pivots:
                q = pow(r[j],-1,p)
                pivots[j] = [a*q%p for a in r]
                break
            v = pivots[j]
            s = r[j]
            for k in range(j,len(r)):
                r[k] = (r[k]-s*v[k])%p
    return len(pivots)


def term(a,y,z,p):
    return sum((g+y+z)//p+g//p-(g+y)//p-(g+z)//p for g in range(a))


def direct():
    count = strict = 0
    for m in range(3,10):
        for y in range(1,m):
            for z in range(1,m-y+1):
                if (m+1-y-z)%2:
                    continue
                h = (m+1-y-z)//2
                rows = [i for i in range(1<<m) if h<=i.bit_count()<h+y]
                cols = [i for i in range(1<<m) if h+z<=i.bit_count()<h+y+z]
                A = [[int(i&j==i) for j in cols] for i in rows]
                assert len(rows)==len(cols)
                for p in [2,3,5,7,11]:
                    if y//p+z//p>=p:
                        continue
                    excess = len(rows)-rank(A,p)
                    lower = sum((comb(m,j)-(comb(m,j-1) if j else 0))*term(h-j,y,z,p)
                                for j in range(h))
                    assert 0<=lower<=excess
                    strict += lower<excess
                    if p*p>m:
                        assert lower==excess
                    count += 1
    return count,strict


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def coefficients(p,k,l):
    # Polynomial in binomial basis from forward differences.
    val = []
    for x in range(l+1):
        t = 1
        for a in range(k+1,k+l+1):
            t = t*(a-x)*pow(a,-1,p)%p
        val.append(t)
    out = []
    while val:
        out.append(val[0])
        val = [(b-a)%p for a,b in zip(val,val[1:])]
    assert out[0]==1
    return out


def pascal():
    rows = pivots = 0
    for p in [2,3,5,7,11]:
        for y,z in product(range(1,27),repeat=2):
            if y>z:
                continue
            k,v = divmod(z,p)
            l,u = divmod(y,p)
            if k+l>=p:
                continue
            E = coefficients(p,k,l)
            for i in range(max(0,u-v),min(u,p-v)):
                t = u-1-i
                r = p-v-i+t
                assert t<r and r+i<p
                # Force zeros at p-1,...,p-i using forward differences
                # on r,...,r+i for the binomial-basis polynomial.
                values = []
                for x in range(r,r+i+1):
                    a = 1
                    for root in range(p-i,p):
                        a = a*(x-root)*pow(r-root,-1,p)%p
                    values.append(comb(x,r)*a%p)
                C = []
                for j in range(i+1):
                    x = r+j
                    C.append((values[j]-sum(c*comb(x,r+b) for b,c in enumerate(C)))%p)
                assert C[0]==1
                pivots += 1
                for w in range(y):
                    n = (k+l+1)*p+t-w
                    assert sum(c*e*choose(n,r+j+d*p) for j,c in enumerate(C)
                               for d,e in enumerate(E))%p==0
                    rows += 1
    return pivots,rows


def higher_powers():
    count = 0
    for p in [17,19,23,29]:
        for q in [p,p*p]:
            r = ((3*p+3)//4)*(q//p)
            for k in (0,2,5):
                for l in (0,1,2):
                    E = coefficients(p,k,l)
                    u,v = q//5,2*q//3
                    for i in [0,q//9]:
                        for w in range(l*q+u):
                            n = (k+l)*q+v+i+r-w
                            # Direct binomials for q=p, split into two
                            # digits for q=p^2 to bound runtime.
                            if q==p:
                                value = sum(e*choose(n,r+d*q) for d,e in enumerate(E))
                            else:
                                value = sum(e*choose(n//p,r//p+d*p) for d,e in enumerate(E))
                            assert value%p==0
                            count += 1
    return count


def formula():
    tests = 0
    for m in (11,25,61,111):
        cut = 2*m+3
        X = [choose(m,(m-t)//2) if t%2 else 0 for t in range(cut+1)]
        for p in (3,5,7,11,13,17):
            for y in range(2,m,2):
                for z in range(y,m-y+1,2):
                    h = (m+1-y-z)//2
                    k,v = divmod(z,p)
                    l,u = divmod(y,p)
                    if k+l>=p:
                        continue
                    a = k+l
                    exact = sum((comb(m,j)-(comb(m,j-1) if j else 0))*term(h-j,y,z,p)
                                for j in range(h))
                    ts = range(abs(u-v)+1,min(u+v,2*p-u-v),2)
                    alt = sum(X[A-t]-X[A+t] for t in ts
                              for A in range((a+2)*p,cut-t+1,2*p))
                    assert alt==exact
                    G = prefix(X,p,a,cut)
                    if ts:
                        lower = G[ts[-1]]-(G[ts[0]-2] if ts[0]>=2 else 0)
                        assert 0<=lower<=exact
                    tests += 1
    return tests


if __name__=='__main__':
    raw,strict = direct()
    pivots,rows = pascal()
    print(json.dumps(dict(raw_matrices=raw,strict_lower_bounds=strict,
                          pascal_pivots=pivots,pascal_rows=rows,
                          higher_power_rows=higher_powers(),
                          endpoint_formula=formula()),indent=2))
