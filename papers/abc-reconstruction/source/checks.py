"""Exact small checks for 'What the abc proofs remember', Python 3.10+, standard library."""
import itertools as it
import json
import math
import random
from pathlib import Path

def rref(rows, width, p, ext=False):
    # ext uses GF(4) = F_2[a]/(a^2+a+1), numbered 0,1,a,a+1
    piv = {}
    for row in rows:
        a = list(row)
        assert len(a) == width
        for i in range(width):
            x = a[i]
            if not x:
                continue
            if i in piv:
                if ext:
                    a = [u ^ mul[x][v] for u,v in zip(a,piv[i])]
                else:
                    a = [(u-x*v)%p for u,v in zip(a,piv[i])]
            else:
                if ext:
                    a = [mul[mul[x][x]][v] for v in a]
                else:
                    inv = pow(x,-1,p)
                    a = [v*inv%p for v in a]
                piv[i] = a
                break
    if not ext: return piv
    for i in reversed(sorted(piv)):
        for j in list(piv):
            if j<i and piv[j][i]:
                x=piv[j][i]
                if ext:
                    piv[j]=[u ^ mul[x][v] for u,v in zip(piv[j],piv[i])]
                else:
                    piv[j]=[(u-x*v)%p for u,v in zip(piv[j],piv[i])]
    return piv

mul = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def perp(rows,w):
    piv=rref(rows,w,2,True)
    return [[int(i==j) if i not in piv else piv[i][j] for i in range(w)]
            for j in range(w) if j not in piv]

def rank4(rows,w):
    return len(rref(rows,w,2,True))

def subspaces4(n):
    # Enumerate each possible row space once via reduced echelon form.
    for r in range(n+1):
        for piv in it.combinations(range(n),r):
            holes=[(i,j) for i,v in enumerate(piv) for j in range(v+1,n) if j not in piv]
            for entries in it.product(range(4), repeat=len(holes)):
                a=[[int(j==v) for j in range(n)] for v in piv]
                for (i,j),v in zip(holes,entries):
                    a[i][j]=v
                yield a

def send(M,S):
    def image(s):
        for row in M:
            for c in range(4):
                val = 0
                for i,x in enumerate(row):
                    val ^= mul[x][s[4*i+c]]
                yield val
    return rank4([list(image(s)) for s in S],4*len(M))

def twist(M):
    return [[mul[x][x] for x in row] for row in M]

def frobenius():
    # The generators of the annihilator are the two coefficients of the pencil.
    lam=2
    B=[[1,0,0,0, 0,1,0,0, 0,0,lam,0],[0,1,0,0, 0,0,1,0, 0,0,0,lam]]
    S=perp(B,12)
    assert len(S)==10
    hist={}
    for M in subspaces4(3):
        r=send(M,S)
        assert r==send(twist(M),S)==(4*len(M) if len(M)<3 else 10)
        hist[r]=hist.get(r,0)+1
    assert hist=={0:1,4:21,8:21,10:1}
    M=perp([[1,0,3, 1,1,0]],6)  # lambda inverse is 3
    T=[s+[0]*12 for s in S]+[[0]*12+s for s in S]
    pair=[send(M,T),send(twist(M),T)]
    assert pair==[19,20]
    return dict(single_copy_ranks=hist, two_copy_matrix=M, two_copy_ranks=pair)

def convolution(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c

def translated(p,cols,carry):
    # Expand (1+t)^i (Z+C(t))^j. C comes from the integral binomial formula.
    cp=[[1]]
    for j in range(max(j for i,j in cols)):
        cp.append(convolution(cp[-1],carry,p))
    for i,j in cols:
        entries={}
        for b in range(j+1):
            co=convolution([math.comb(i,a)%p for a in range(i+1)],cp[j-b],p)
            for a,v in enumerate(co):
                if (z:=v*math.comb(j,b)%p):
                    entries[a,b]=z
        yield entries

def nullity(p,cols,allowed,carry):
    rows={}
    for h,col in enumerate(translated(p,cols,carry)):
        for (a,b),val in col.items():
            if not allowed(a,b):
                rows.setdefault((a,b),[0]*len(cols))[h]=val
    return len(cols)-len(rref(rows.values(),len(cols),p))

def jets():
    total=0
    cubics=[]
    relaxing=0
    for p in (3,5,7,11,13,17,19):
        carry=[0]+[-(math.comb(p,i)//p)%p for i in range(1,p)]
        assert carry==[0]+[(-1)**i*pow(i,-1,p)%p for i in range(1,p)]
        a=(3*p-1)//2
        for D in range(1,6):
            for W in sorted({a*D-1,a*D,a*D+1,a*D+D,a*D+D+2}):
                cols=[(i,j) for j in range(D+1) for i in range(p*(D-j),W-p*j+1)]
                dim=nullity(p,cols,lambda i,j:i+p*j>=p*D,carry)
                assert dim==sum(max(0,W-a*D-j+1) for j in range(D+1))
                total+=1
                if D==2 and W==3*p:
                    cubics.append((p,dim))
        # Test the uncapped support criterion for i=0, k nonzero in [-r,r].
        for r in sorted({2,p-1}) if p<=11 else []:
            for D in range(1,6):
                for M in range(D,2*D+1):
                    def fits(i,j):
                        return (i+p*j<=p*M and
                            all(k*i+p*(k-1)*j>=-p*(D-D*max(k,0)+M*max(-k,0))
                                for k in range(-r,r+1) if k))
                    cols=[(i,j) for j in range(M+1) for i in range(p*(M-j)+1) if fits(i,j)]
                    dim=nullity(p,cols,fits,carry)
                    if dim:
                        assert r*(5*p+1)*M >= ((7*p-1)*r-8*p)*D
                    relaxing+=1
    return dict(filtered_spaces=total, dimensions_at_cubic_budget=cubics,
                uncapped_chart_spaces=relaxing)

# Evaluate Witt addition with [1] by ghost recursion in Z[t]/(f), followed by
# reduction mod p. The exact divisions work before reduction. The residue
# polynomials used below are irreducible, also checked by the field table.
def shift_table(p,f,n):
    m=len(f)-1
    q=p**m
    def dec(x): return tuple((x//p**i)%p for i in range(m))
    def enc(x): return sum(v%p*p**i for i,v in enumerate(x))
    def times(x,y):
        a=[0]*(2*m-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                a[i+j]+=u*v
        for i in reversed(range(m,len(a))):
            for j,b in enumerate(f[:-1]):
                a[i-m+j]-=a[i]*b
        return tuple(a[:m])
    def power(x,h):
        z=dec(1)
        while h:
            if h%2: z=times(z,x)
            x=times(x,x)
            h//=2
        return z
    def shift(x):
        z=[]
        for j in range(n):
            raw=list(dec(1))
            for i in range(j+1):
                left=power(dec(x[i]),p**(j-i))
                right=power(z[i],p**(j-i)) if i<j else dec(0)
                raw=[v+p**i*(u-w) for v,u,w in zip(raw,left,right)]
            assert all(v%p**j==0 for v in raw)
            z.append(tuple(v//p**j for v in raw))
        return tuple(map(enc,z))
    prod=[[enc(times(dec(i),dec(j))) for j in range(q)] for i in range(q)]
    assert all(len(set(row))==q for row in prod[1:])
    sub=[[enc([x-y for x,y in zip(dec(i),dec(j))]) for j in range(q)] for i in range(q)]
    inv=[0]+[row.index(1) for row in prod[1:]]
    def eval_monomial(x,e):
        v=1
        for xi,ei in zip(x,e):
            v=prod[v][enc(power(dec(xi),ei))]
        return v
    def mons(d,h):
        if d==1:
            yield (h,)
        else:
            for i in range(h//p**(d-1)+1):
                for a in mons(d-1,h-i*p**(d-1)):
                    yield a+(i,)
    mon=list(mons(n,p**n))[1:]
    assert all(e[0]!=p**n for e in mon)
    piv={}
    probes=[]
    rng=random.Random(157)
    sample=(tuple(rng.randrange(q) for _ in range(n)) for _ in range(150))
    for x in it.chain(sample,it.product(range(q),repeat=n)):
        y=shift(x)
        row=[sub[eval_monomial(x,e)][eval_monomial(y,e)] for e in mon]
        for i in range(len(row)):
            r=row[i]
            if not r: continue
            if i not in piv:
                piv[i]=[prod[inv[r]][z] for z in row]
                probes.append(x)
                break
            row=[sub[u][prod[r][v]] for u,v in zip(row,piv[i])]
        if len(piv)==len(mon): break
    if q>p**n: assert len(piv)==len(mon)
    if n==3 and q==p: assert len(piv)<len(mon)
    return dict(p=p,n=n,q=q,modulus=f,unknowns=len(mon),rank=len(piv),probes=probes)

def main():
    results=dict(frobenius=frobenius(),jets=jets(),
      learning=[shift_table(p,f,n) for p,f,n in
       [(2,[0,1],3),(2,[1,1,0,0,1],3),(3,[0,1],3),(3,[1,0,2,1],2),
        (3,[2,1,0,0,1],3),(2,[1,0,1,0,0,1],4)]])
    print(json.dumps(results,indent=2))
if __name__=='__main__': main()
