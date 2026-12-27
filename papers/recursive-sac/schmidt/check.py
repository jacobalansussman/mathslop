"""Exact checks for the six-site application and its finite ordered products.
Python 3.9+, standard library only. Input coefficients are integers.
Nonzero determinants modulo a prime certify nonzero determinants over Q.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod
from collections import Counter

p = 1009
n = 5
I = range(n)
pairs = list(product(I, repeat=2))
quad = list(product(I, repeat=4))

def rank(a):
    a = [[v % p for v in row] for row in a]
    r = 0
    for c in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][c]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        pivot = a[r]
        inv = pow(pivot[c], -1, p)
        for j in range(r+1, len(a)):
            if not a[j][c]:
                continue
            f = a[j][c] * inv % p
            for k in range(c, len(pivot)):
                a[j][k] = (a[j][k] - f*pivot[k]) % p
        r += 1
        if r == len(a):
            break
    return r

def flatten(T, S):
    rows = ['ABCDEF'.index(i) for i in S]
    cols = [i for i in range(6) if i not in rows]
    out = [[0]*(5**len(cols)) for _ in range(5**len(rows))]
    def idx(key,jj):
        v=0
        for j in jj:
            v=5*v+key[j]
        return v
    for key,x in T.items():
        out[idx(key,rows)][idx(key,cols)]=x
    return rank(out)

def mask(row,side,h):
    a,b,c,d=row
    if side==0:
        return (a!=c,(d-b)%n<3)
    return ((a-b-h)%n!=0,(d-c)%n<3)

def support(h,side):
    return {x for x in quad if mask(x,side,h)!=(True,False)}

def blowup(T,side,h,low,rng):
    # The four-by-three and one-by-two arrays use independent slice mixtures.
    U = [(a,f) for a,f in pairs if ((a-f-side*h)%n!=0)==low]
    V = [(f,d) for f,d in pairs if ((d-f)%n<3)==low]
    m,k = (4,3) if low else (1,2)
    assert m*len(V)==k*len(U)
    coeff = {(i,j):[rng.randrange(p) for _ in pairs] for i,j in product(range(m),range(k))}
    def block(a,b,c,d,i,j):
        if side:
            b,c=c,b
        return sum(w*T.get((a,b,c,d,e,f),0) for w,(e,f) in zip(coeff[i,j],pairs)) % p
    return rank([[block(a,b,c,d,i,j) for j in range(k) for a,c in U]
                  for i in range(m) for b,d in V])

def check_family(h):
    rng=Random(551000+h)
    P,Q=support(h,0),support(h,1)
    assert len(P)==len(Q)==425
    for L in (P,Q):
        for i in range(4):
            assert set(Counter(x[i] for x in L).values())=={85}
    # Hard masks. Each centered correlation uses the standard uniform measure.
    tr=len(P&Q)
    assert tr==[295,290,285,285,290][h]
    assert sum((F(x in P)-F(17,25))*(F(x in Q)-F(17,25)) for x in quad)==tr-289
    # Every proper subset of the four edge indicators factors exactly.
    def flags(x):
        a,b,c,d=x
        return (int(a!=c),int((d-b)%n<3),int((a-b-h)%n!=0),int((d-c)%n<3))
    meas=(F(4,5),F(3,5),F(4,5),F(3,5))
    for j in range(5):
        for cols in combinations(range(4),j):
            val=sum(prod(flags(x)[i]-meas[i] for i in cols) for x in quad)
            assert val==(625 if j==0 else tr-289 if j==4 else 0)
    T={row+(e,f):rng.randrange(p) for row in sorted(P&Q) for e,f in pairs}
    cuts=('ABC','AD','BC','EF','ABE','ABF','ACE','ACF')
    ranks=[flatten(T,S) for S in cuts]
    assert ranks[:4]==[125,25,25,25]
    # Upper bound for each triple rank from the low and high blocks.
    assert max(ranks[4:])<=100
    assert prod(ranks[1:])>=ranks[0]**4
    ex=[blowup(T,side,h,lo,rng) for side in range(2) for lo in [True,False]]
    assert ex==[60,10,60,10]
    print('shift',h, 'intersection',tr,'ratio',F(tr,289),'ranks mod',p,ranks,'blowups',ex)

def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):
    return sum(A[i][i] for i in range(len(A)))
def kron(A,B):
    return [[a*b for a in r for b in s] for r in A for s in B]
def check_returns():
    P=[[F(i==j and i<2) for j in range(3)] for i in range(3)]
    Q=[[F(1),0,0],[0,F(9,25),F(12,25)],[0,F(12,25),F(16,25)]]
    assert mm(Q,Q)==Q
    R=mm(P,mm(Q,P))
    A=R
    for m in range(1,10):
        assert tr(A)==1+F(9,25)**m
        assert tr(kron(A,A))==tr(A)**2
        A=mm(A,R)
    print('noncommuting projections, powers 1 through 9 verified')
    # Holomorphic disk examples. Each system is truncated modulo z^k.
    for k in range(1,8):
        gaps=[]
        for c in (0,1):
            M=[[0 for _ in range(2*k)] for _ in range(2*k)]
            for j in range(k):
                M[j][k+j]=c
                if j+1<k:
                    M[j+1][j]=M[k+j+1][k+j]=1
            gaps.append(2*k-rank(M))
        assert gaps==[2,min(k,2)]
    print('jet lengths verified through order 7')

def check_motion():
    # At d=(1,0,0), P_B=P_C kill the first basis vector.
    # T(d)=d_B X_AC + d_C X_AB - d_A X_BC for symmetric X.
    # Check the jet identity after quotient by private lines and the two
    # alternating spaces. A 3-dimensional ambient space keeps a nonzero quotient.
    J=range(3)
    def T(d,M):
        return {(a,b,c): d[b]*M[a][c]+d[c]*M[a][b]-d[a]*M[b][c]
                for a,b,c in product(J,repeat=3)}
    def project(d,t):
        # projection e_0 -> -t e_1, e_1,e_2 fixed, for d=e_0+t e_1
        return {(a,b,c): d[a,b,c]-t*(b==1)*d[a,0,c]-t*(c==1)*d[a,b,0]
                +t*t*(b==1)*(c==1)*d[a,0,0] for a,b,c in product([1,2],repeat=3)}
    def sym(X):
        s=Counter()
        for abc,v in X.items():
            if all(abc):
                s[tuple(sorted(abc))]+=v
        return s
    total=0
    for i in J:
        for j in range(i,3):
            M=[[int({a,b}=={i,j}) for b in J] for a in J]
            # central difference corrected for the degree-three term
            def y(t):
                return project(T((1,t,0),M),t)
            L=[y(t) for t in (-2,-1,1,2)]
            dy={x:F(L[0][x]-8*L[1][x]+8*L[2][x]-L[3][x],12) for x in L[0]}
            rhs=sym(T((0,1,0),M))
            lhs=sym(dy)
            assert all(lhs[x]==-rhs[x] for x in set(lhs)|set(rhs))
            total+=any(rhs.values())
    assert total>0
    print('projected first-jet identity, six symmetric basis tests,',total,'nonzero')
def check_polynomial():
    # The triquadratic example. Columns are the x0 and non-x0 derivative
    # monomials, coded by their exponent lists with repeated variable labels.
    from collections import defaultdict
    from itertools import combinations_with_replacement as multisets
    for l in range(2,5):
        y=range(l)
        two=list(multisets(y,2))
        m=len(two)
        poly=[((0,1+i*m+j),a,b) for i,a in enumerate(two) for j,b in enumerate(two)]
        def derive(f,i,j):
            result=defaultdict(int)
            for key,val in f.items():
                r=key[i].count(j)
                if r:
                    x=list(key[i])
                    x.remove(j)
                    result[key[:i]+(tuple(x),)+key[i+1:]]+=r*val
            return result
        def layer(fs,i,variables):
            out=[]
            for f in fs:
                for j in variables:
                    g=derive(f,i,j)
                    if g:out.append(g)
            return out
        def dimension(fs):
            # Sparse exact elimination over F_1009.
            piv={}
            for f in fs:
                w={x:a%p for x,a in f.items() if a%p}
                while w:
                    h=min(w)
                    if h not in piv:
                        c=pow(w[h],-1,p)
                        piv[h]={x:a*c%p for x,a in w.items()}
                        break
                    c=w[h]
                    for x,a in piv[h].items():
                        w[x]=(w.get(x,0)-a*c)%p
                        if not w[x]:del w[x]
            return len(piv)
        f=[dict.fromkeys(poly,1)]
        xx=range(m*m+1)
        x=layer(f,0,xx)
        xy=layer(x,1,y)
        vals=[dimension(g) for g in [xy,layer(xy,2,y),layer(xy,1,y),
                        layer(x,0,xx),layer(layer(f,1,y),1,y)]]
        assert vals==[l*(m+1),2*l*l,2*m,m*m,m]
        steps=[]
        for k in range(1,l+1):
            # Here the common kernel in the first summand has a monomial basis.
            bank=[w for w in xy if all(key[0]==(0,) for key in w)
                    and not layer([w],2,range(k))]
            assert dimension(bank)==l*(l-k)*(l-k+1)//2
            steps.append(dimension(layer(bank,2,y)))
        assert steps==[l*(l-k) for k in range(1,l+1)]
        print('triquadratic n',l,'p,t,R,h,b',vals,'I_k',steps)

def check_rate():
    law=Counter((int(a!=c)-int((d-b)%5<3),int(a!=b)-int((d-c)%5<3))
                for a,b,c,d in quad)
    assert [[law[i,j] for j in (-1,0,1)] for i in (-1,0,1)]==[
                [15,30,30],[30,220,100],[30,100,70]]
    # Laurent polynomials have exponents -2,...,2, so five points suffice.
    for r in map(F,range(1,6)):
        Joint=sum(c*r**(i+j) for (i,j),c in law.items())/625
        f=(14+8*r+3/r)/25
        assert Joint==f*f+F(6,625)*(r+1/r-2)**2
    lo,hi=F(6161769,10**7),F(6161770,10**7)
    def der(r):return 140*r+200-60/r**2-30/r**3
    assert der(lo)<0<der(hi)
    lower=(70*lo**2+200*lo+280+60/hi+15/hi**2)/625
    bound=F(244949,100000)
    assert bound**2>6
    assert lower>F(5003,5000)*((14+4*bound)/25)**2
    print('recomputed power flags: exact exponential rate > 5003/5000')
    counts={(0,0):1}
    for N in range(1,33):
        tmp=Counter()
        for (i,j),v in counts.items():
            for (a,b),freq in law.items():
                tmp[i+a,j+b]+=v*freq
        counts=tmp
        assert sum(counts.values())==625**N
        if N in (1,2,4,8,16,32):
            both=sum(v for (i,j),v in counts.items() if i<=0 and j<=0)
            one=sum(v for (i,j),v in counts.items() if i<=0)
            assert both*625**N>one**2
            print('N',N,'ratio (decimal)',format(float(F(both*625**N,one**2)),'.8f'))

if __name__=='__main__':
    check_returns()
    for shift in I:
        check_family(shift)
    check_motion()
    check_polynomial()

    check_rate()

