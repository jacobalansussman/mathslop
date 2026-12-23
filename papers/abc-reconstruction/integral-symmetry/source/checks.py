"""Exact checks on sign patterns, Fourier weights and the symmetric construction."""
from math import comb
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from certificate import bounds, decimal, ln2lo, ln_ratio, logfac, Q
import json


def masks():
    votes = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    signs = list(product([-1,1],repeat=3))
    atoms = set(product([-1,1],repeat=4))-{(1,)*4,(-1,)*4}
    targets = {a for a in atoms if abs(sum(a))==2}
    for a in targets:
        images=set()
        for g in signs:
            b=[]
            for v in votes:
                w=tuple(x*y for x,y in zip(v,g))
                if w in votes:
                    b.append(a[votes.index(w)])
                else:
                    b.append(-a[votes.index(tuple(-x for x in w))])
            images.add(tuple(b))
        assert images==targets
    assert len(targets)>len(atoms-targets)
    return dict(patterns=len(atoms),terminals=len(targets),flips=len(signs))


def weight(n,j):
    if j%2==0 or j>n:
        return F(0)
    a,s=n//2,j//2
    return F(n*comb(2*a,a)**2*comb(a,s)**2, j*4**(2*a)*comb(2*a,2*s))


@lru_cache(None)
def corr(n,d):
    # Directly count two majority votes in a binary adapted basis.
    return F(sum(comb(n-d,i)*comb(d,j)*
                 (1 if (2*(i+j)<n)==(2*(i+d-j)<n) else -1)
                 for i in range(n-d+1) for j in range(d+1)),2**n)


def signed(n,d,j):
    return F(sum((-1)**i*comb(d,i)*comb(n-d,j-i)
                 for i in range(j+1)),comb(n,j))


def sampling():
    count=0
    for n in range(1,24,2):
        for k in range(1,n+1,2):
            assert sum(weight(k,i) for i in range(1,k+1,2))==1
            tv=1-sum(weight(n,i) for i in range(1,k+1,2))
            for d in range(n+1):
                observed=sum(comb(d,i)*comb(n-d,k-i)*corr(k,i)
                             for i in range(k+1))/comb(n,k)
                calculated=sum(weight(k,i)*signed(n,d,i) for i in range(1,k+1,2))
                assert observed==calculated
                assert abs(observed-corr(n,d))<=2*tv
                count+=1
    return count


def atan_interval(t):
    a = sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(10))
    return a,a+t**21/21


def estimate(k=327):
    # Machin's formula and alternating series give an upper bound for pi.
    pi_hi=16*atan_interval(F(1,5))[1]-4*atan_interval(F(1,239))[0]
    partial=sum(F(comb(2*s,s),4**s*(2*s+1)) for s in range(k//2+1))
    error=F(1,2)-partial/pi_hi
    assert error<F(14027,1000000)
    # The height bound used for the selected coordinates.
    h=ln_ratio(4,3)[1]/ln2lo*F(k*comb(k-1,k//2),4*2**k)
    assert h<F(3,4)
    return dict(sample_size=k, pair_error_upper=decimal(error,True),
                height_upper=decimal(h,True))


def walk(n):
    return [(2*j-n,F(comb(n,j),2**n)) for j in range(n+1)]


def suffix_checks():
    tests=0
    for m,b,c in product(range(1,18,2),[2,4,6,8],[2,4,6]):
        l,h,r,s,d,e=bounds(m,b,c,cutoff=23)
        # Short walks are exact on this probability grid. Bound the
        # determinant by multiplicative binomials and direct integer powers.
        low=high=R=delta=0
        for (x,px),(y,py),(z,pz) in product(walk(m),walk(b),walk(c)):
            w=px*py*pz
            R+=w*(x>abs(y)+abs(z))
            delta+=w*(abs(y+z)<x<=abs(y)+abs(z))
            if min(y,z)>0 and x>y+z:
                g=(x-1-y-z)//2
                a=comb(g+y+z,y)
                b0=comb(g+y,y)
                raw=(a**512).bit_length()-(b0**512).bit_length()
                low+=2*w*F(raw-1,512)
                high+=2*w*F(raw+1,512)
        assert r==s==R and d==e==delta
        assert low<=h and l<=high
        tests+=1
    # Check the series verifier on independent small integer powers.
    g=logfac(1401)
    for j in range(1,len(g)):
        assert ((g[j]-g[j-1])*1024)//Q == (j**1024).bit_length()-1
    return tests


def mixtures():
    n = 53567
    def height(k):
        return ln_ratio(4,3)[1]/ln2lo*F(k*comb(k-1,k//2),4*2**k)

    h = height(n)
    out = dict(n=n, full_height_upper=decimal(h,True))
    for k,weight in [(1,F(73,1000)), (327,F(1,10000))]:
        avg = weight*h + (1-weight)*height(k)
        assert avg<F(3,4)
        out[str(k)]=dict(full_share=str(weight),height_upper=decimal(avg,True))
    return out


def balls():
    # For every binary center, check the selected coordinate sets. By
    # relabeling this suffices for every choice of two symbols per site.
    # A ball about zero is common to all length-k tests only when k=n.
    edges = samples = 0
    for n in range(1,10,2):
        r=n//2
        universe=set(range(2**n))
        centers=[x for x in universe if x.bit_count()<=r]
        def intersection(allowed,mask):
            result=universe.copy()
            for w in allowed:
                result={x for x in result if 2*((x^w)&mask).bit_count()<mask.bit_count()}
                if not result:
                    break
            return result
        for k in range(1,n+1,2):
            assert intersection(centers,(1<<k)-1)==({0} if n==k else set())
            samples+=1
        for i in range(n):
            j=1<<i
            both=[x for x in centers if (x^j).bit_count()<=r]
            assert intersection(both,2**n-1)=={0,j}
            edges+=1
    return dict(edges=edges,sample_sizes=samples)


def ternary_recovery(n,k):
    # Direct linear-algebra check in characteristic two. The three
    # primitive lines remain distinct there. For each z test a complete
    # ternary ball of centers, using dual constraints for its intersection.
    from itertools import combinations
    assert n%2==k%2==1 and k<n
    D=2**n
    words=list(product(range(3),repeat=n))
    def tensor(vectors):
        x=1
        width=1
        for a in vectors:
            x=(x if a&1 else 0) | ((x<<width) if a&2 else 0)
            width*=2
        return x

    def insert(rows,x):
        while x:
            i=x.bit_length()-1
            if i not in rows:
                rows[i]=x
                return
            x^=rows[i]

    def restrictions(w,subset):
        # Dual tensor forms vanishing when a selected majority is forced.
        # For each site the first covector annihilates the marked line.
        for mask in range(D):
            if 2*(mask&subset).bit_count()>subset.bit_count():
                yield tensor(((2,1,3)[a] if mask>>i&1 else (1,2,1)[a])
                             for i,a in enumerate(w))

    sets=[sum(1<<i for i in S) for S in combinations(range(n),k)]
    tables={s:{w:list(restrictions(w,s)) for w in words} for s in sets+[D-1]}
    recovered={}
    for z in words:
        line=tensor(a+1 for a in z)
        centers=[w for w in words if 2*sum(i!=j for i,j in zip(w,z))<n]
        for s,table in tables.items():
            rows={}
            for w in centers:
                for v in table[w]:
                    insert(rows,v)
                if len(rows)==D:
                    break
            if s==D-1:
                assert len(rows)==D-1
                assert all((v&line).bit_count()%2==0 for v in rows.values())
                insert(recovered,line)
            else:
                assert len(rows)==D
    assert len(recovered)==D
    return dict(n=n,k=k,centers=len(words),subsets=len(sets),
                recovered_dimension=len(recovered))


if __name__=="__main__":
    print(json.dumps(dict(action=masks(),pair_comparisons=sampling(),
                          estimates=estimate(),walk_enclosures=suffix_checks(),
                          logarithm_checks=1401,mixtures=mixtures(),balls=balls(),
                          recovery=[ternary_recovery(3,1),ternary_recovery(5,3)]),indent=2))
