"""Integer and rational certificates for Note 8. No third-party dependencies."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, combinations, product
from math import isqrt
from pathlib import Path
import json


def require(v, where="failed"):
    if not v:
        raise ArithmeticError(where)


# Upper bounds on 2**x. Divide each fractional bit into an independent factor.
D = 1 << 80
BITS = 48
U = 1 << BITS
roots = [2*D]
for _ in range(BITS):
    roots.append(isqrt(D * roots[-1]) + 1)


@lru_cache(None)
def power_up(x):
    whole, rem = divmod(-((-x.numerator * U)//x.denominator), U)
    y = D
    while rem:
        pos = rem.bit_length()
        y = (y * roots[1 + BITS - pos] + D - 1) // D
        rem -= 1 << (pos-1)
    return F(y, D) * F(2)**whole


@lru_cache(None)
def log_up(x):
    """Normalize to [1,2), then obtain binary digits by squaring up."""
    a, b = x.numerator, x.denominator
    require(a>0)
    shift = a.bit_length()-b.bit_length()
    if shift<0:
        a <<= -shift
    else:
        b <<= shift
    if a<b:
        shift -= 1
        a *= 2
    y = (a*D+b-1)//b
    ans = shift
    if y >= 2*D:
        return F(shift+1)
    for _ in range(BITS):
        y = (y*y+D-1)//D
        ans *= 2
        if y >= 2*D:
            ans += 1
            y = (y+1)//2
    # At this point log2(y/D) is at most one.
    require(D <= y <= 2*D)
    return F(ans+1,U)


def dec(x, upper=True, places=12):
    z = F(x) * 10**places
    k = -(-z.numerator//z.denominator) if upper else z.numerator//z.denominator
    return ('-' if k<0 else '') + str(abs(k)//10**places) + '.' + str(abs(k)%10**places).zfill(places)


def weights(row):
    require(all(type(v) is int and v>=0 for v in row) and sum(row)>0)
    return tuple(F(v,sum(row)) for v in row)


def kl_up(p,q):
    return sum(a * log_up(a/b) for a,b in zip(p,q) if a)


def channel():
    data=json.loads(Path(__file__).with_name('channel.json').read_text())
    A=list(permutations(range(4),2))
    pi,mu,nu,mu2,nu2,v1,v2 = [
        tuple(map(weights,data[name])) for name in
        ('channel','cover','initial','cover_final','initial_final','last_cover','last_initial')]
    tau=(1,0,2,3)
    g=(1,0,3,2,4,5,6,7)
    require(all(len(x)==8 for x in pi+mu+nu+mu2+nu2))
    require(len(pi)==12 and len(mu)==len(mu2)==1 and len(nu)==len(nu2)==4)
    require(len(v1)==len(v2)==8 and all(len(x)==4 for x in v1+v2))
    bounds=[]
    for i,(a,y) in enumerate(A):
        p=pi[i]
        j=A.index((tau[a],tau[y]))
        require(tuple(p[t] for t in g)==pi[j])
        require(all(not p[s] or g[s]==s or not p[g[s]] for s in range(8)))
        for r in (mu,mu2):
            require(tuple(r[0][t] for t in g)==r[0])
        for v in (v1,v2):
            require(all(v[g[t]][tau[y]]==v[t][y] for t in range(8)))
        def final(v):
            return sum(t*log_up(1/v[s][y]) for s,t in enumerate(p) if t)
        bounds.append((kl_up(p,mu[0]), 1+kl_up(p,nu[a]),
                       kl_up(p,mu2[0])+final(v1)-1, kl_up(p,nu2[a])+final(v2)))
    # Check both deterministic refinements with the switch setting
    # available at the receiver. This checks the local transition,
    # not a finite block code for the limiting list construction.
    traces = supported = 0
    for (a,y),b,c in product(A, range(2), range(2)):
        traces += 1
        d = tau[y] if b and c else y
        a2 = tau[a] if b and c else a
        p, q = pi[A.index((a,y))], pi[A.index((a2,d))]
        for s,pr in enumerate(p):
            if not pr:
                continue
            supported += 1
            orbit = {s,g[s]}
            t = g[s] if b and c else s
            require({r for r in orbit if p[r]} == {s})
            require({r for r in orbit if q[r]} == {t} and q[t] == pr)
            require(v1[t][d]>0 and v2[t][d]>0)
    mx=[max(b) for b in zip(*bounds)]
    require(max(mx)<F(1629394693,10**9))
    law=weights(data['law'])
    require(len(law)==len(A))
    for i,(a,y) in enumerate(A):
        require(law[i]==law[A.index((tau[a],tau[y]))])
    m=[sum(t*p[s] for t,p in zip(law,pi)) for s in range(8)]
    lo=-sum(t*u*log_up(m[s]/u) for t,p in zip(law,pi) for s,u in enumerate(p) if u)
    require(lo>F(1629394692,10**9))
    return dict(interval_upper=list(map(dec,mx)),fixed_channel_lower=dec(lo,False),
                row_counts=len(A),traces=traces,supported_transitions=supported,
                labels=len(g),orbits=len(set(min(s,g[s]) for s in g)))


LAMBDA=40
ALPHA=F(155,1000)
BETA=F(36,100)
ETA=F(5,10**6)


def bound_q(small,bad):
    order=(3,1,2,0) if bad else (3,2,1,0)
    pool=[]
    for i,j in enumerate(order):
        pool.append((ALPHA*(i>=2)-LAMBDA*small[j],1))
        while len(pool)>1 and pool[-1][0]>pool[-2][0]:
            a,n=pool.pop()
            b,m=pool.pop()
            pool.append(((a*n+b*m)/(n+m),n+m))
    return log_up(sum(n*power_up(a) for a,n in pool))


@lru_cache(None)
def term(x):
    return x*log_up(1/x) if x else F(0)


def certificate(bad):
    stats=dict(boxes=0,empty=0,accepted=0,depth=0)
    def rec(lo,hi,dep):
        stats['boxes']+=1
        stats['depth']=max(stats['depth'],dep)
        l,m,n=lo
        L,M,N=hi
        M=min(L,M)
        N=min(M,N)
        if m>L or n>M or 2*l+m+n>1:
            stats['empty']+=1
            return
        small=(max(F(1,4),l,1-L-M-N),l,m,n)
        # Largest entropy and largest lower-two mass under the coordinate caps.
        p=[F(1),L,M,N]
        rest=F(1)
        for j in (3,2,1,0):
            p[j]=min(p[j],rest/(j+1))
            rest-=p[j]
        require(rest==0 and p==sorted(p,reverse=True))
        val=sum(map(term,p))+ALPHA*(p[2]+p[3])+bound_q(small,bad)+BETA*bad
        if val<=2+ETA:
            stats['accepted']+=1
            return
        require(dep<90,(lo,hi,val))
        i=dep%3 if bad or L<F(35,100) else max(range(3),key=lambda j: ((L-l)**2 if j==0 else hi[j]-lo[j]))
        mid=(lo[i]+hi[i])/2
        rec(lo,hi[:i]+(mid,)+hi[i+1:],dep+1)
        rec(lo[:i]+(mid,)+lo[i+1:],hi,dep+1)
    rec((F(0),)*3,(F(1,2),F(1,2),F(1,4)),0)
    return stats


def orbits(g):
    n=len(g)
    pairs=list(permutations(range(n),2))
    unvisited=list(map(frozenset,combinations(range(n), n//2)))
    while unvisited:
        v=unvisited[0]
        seq=[]
        while v not in seq:
            seq.append(v)
            unvisited.remove(v)
            v=frozenset(g[x] for x in v)
        sizes=[sum(x in k and y not in k for k in seq) for x,y in pairs]
        yield seq,[F(int(b>0),len(seq)*(n//2)**2) for b in sizes]


def check_projection(g,law,z):
    pairs=list(permutations(range(len(g)),2))
    obs=list(orbits(g))
    w=[law(s) for s,v in obs]
    require(all(t>=0 for t in w) and sum(w)==1)
    for seq,v in obs:
        require(sum(z(i,j)*t for (i,j),t in zip(pairs,v))<=1)
    for p,(i,j) in enumerate(pairs):
        require(sum(t*v[p] for t,(_,v) in zip(w,obs))*z(i,j)*len(pairs)==1)
    return sorted(len(seq) for seq,v in obs)


def projections():
    counts={}
    for g in permutations(range(4)):
        fixed=[i for i in range(4) if i==g[i]]
        if len(fixed)==2:
            kind='transposition'
            z=lambda i,j: 1+int(i in fixed and j in fixed)
            mass=lambda seq:F(len(seq),6)
            val=F(1,6)
        elif len(fixed)==1:
            kind='three_cycle'
            z=lambda i,j: 1+int(i in fixed or j in fixed)
            mass=lambda seq:F(1,2)
            val=F(1,2)
        elif all(g[g[i]]==i for i in range(4)):
            kind='identity' if len(fixed)==4 else 'double_swap'
            z=lambda i,j:1
            mass=lambda seq:F(len(seq),6)
            val=F(0)
        else:
            kind='four_cycle'
            z=lambda i,j:1+int(j==g[g[i]])
            mass=lambda seq:F(len(seq),6)
            val=F(1,3)
        shape=check_projection(g,mass,z)
        require(F(sum(z(i,j)-1 for i,j in permutations(range(4),2)),12)==val)
        d=counts.setdefault(kind,dict(count=0,orbits=shape,loss=str(val)))
        require(d['orbits']==shape)
        d['count']+=1
    rows=[]
    for m in (3,5,7):
        g=tuple(i^1 for i in range(2*m))
        def mass(seq):
            return F(int(all((i^1) not in seq[0] for i in seq[0])),2**(m-1))
        def z(i,j):
            return F(m if (i^1)==j else 2*m, 2*m-1)
        shape=check_projection(g,mass,z)
        rows.append(dict(colors=2*m,orbits=len(shape)))
    return dict(four=counts,odd_pairs=rows)


def margins():
    out={}
    # kappa = component constant. b = maximum weighted outside mass ratio.
    for kind,kappa,loss,b,claimed in [
            ('transposition',F(3415,1000),F(1,6),F(5,2),F(115,10**7)),
            ('three_cycle',F(23,2),F(1,2),F(1,2),F(102,10**7)),
            ('four_cycle',F(166,10),F(1,3),F(1),F(39,10**7))]:
        u=F(1,1024)
        L=2*kappa*max(10/ALPHA,23/BETA)
        penalty=F(145,100)*(b*u+(2*kappa-1)*(u+u*u)+2*kappa*5*F(1,8192))
        result=(loss-penalty-L*ETA)/(4*kappa+L*(1+LAMBDA*F(694,1000)))
        require(result>claimed)
        out[kind]=dict(guaranteed_excess=dec(result,False),rounded_down=str(claimed))
    require(1415**2>2*10**6 and 1414**2<2*10**6)
    require(F(1,2-F(1733,1000)) * 2+4 < F(23,2))
    require(1733**2>3*10**6)
    # 1/(2 sin^2(pi/16)) = 2 / (2 - sqrt(2 + sqrt(2))).
    require(1848**2>2*10**6+1415*1000)
    require(F(2,2-F(1848,1000))+F(3415,1000)<F(166,10))
    # ln 2 from 2 atanh(1/3), using a geometric tail.
    partial=sum(F(2,(2*i+1)*3**(2*i+1)) for i in range(6))
    require(F(100,145)<partial<partial+F(9,4*3**13)<F(694,1000))
    return out


def order_checks():
    # Rearrangement check for weakly decreasing p and q. Nonnegative
    # combinations of initial runs of ones give all such pairs.
    count=0
    for order in permutations(range(4)):
        mismatch=set(order[:2])!={2,3}
        low=(3,1,2,0) if mismatch else (3,2,1,0)
        for i,j in product(range(1,5),repeat=2):
            require(sum(k<i for k in order[:j])>=sum(k<i for k in low[:j]))
            count+=1
    return count


if __name__=='__main__':
    print(json.dumps(dict(channel=channel(),projections=projections(),margins=margins(),
                    order_tests=order_checks(),aligned=certificate(False),mismatch=certificate(True)),indent=2))
