"""Exact finite checks for When pair ranks force majority. Python >= 3.10."""
from itertools import combinations, permutations, product
from math import comb
from fractions import Fraction
from collections import Counter
import json


def cube(n):
    return range(1 << n)


def faces(n):
    for i, j in combinations(range(n), 2):
        a,b=1<<i,1<<j
        for x in cube(n):
            if x & (a|b) == 0:
                yield x,x^a,x^b,x^a^b


def majority(n,z):
    return sum(1<<x for x in cube(n) if 2*(x^z).bit_count()<n)


def odd_rules(n):
    # low half of table free, high half forced in reverse order
    m=1<<(n-1)
    for x in range(1<<m):
        yield x+sum((1<<(2*m-1-j)) for j in range(m) if not x>>j&1)


def edges(n,f):
    return {(x,x^(1<<j)) for x in cube(n) for j in range(n)
            if not x>>j&1 and (f>>x^f>>(x^(1<<j)))&1}


def clean(n):
    sq=[sum(1<<v for v in face) for face in faces(n)]
    maj={majority(n,z) for z in cube(n)}
    threshold=n*comb(n-1,n//2)
    cnt=Counter()
    for f in odd_rules(n):
        if any((f&m).bit_count()==2 for m in sq):
            continue
        crossing=edges(n,f)
        assert len(crossing)>=threshold
        assert (len(crossing)==threshold)==(f in maj)
        assert any(edges(n,g)<=crossing for g in maj)
        cnt[len(crossing)]+=1
    assert cnt[threshold]==len(maj)
    return dict(odd_rules=1<<(1<<(n-1)), no_balanced_face=dict(sorted(cnt.items())))


def square():
    for a,b,c,d in product((0,1),repeat=4):
        edge=(a!=b)+(a!=c)+(b!=d)+(c!=d)
        diag=(a!=d)+(b!=c)
        chess=a==d and b==c and a!=b
        stripe=(a+b+c+d==2) and not chess
        assert edge-2*diag==4*chess-2*stripe
    return 16


def binary(n):
    # Fast Walsh transform. Multiplicity for each sign is the squared
    # integer coefficient before normalization.
    N=1<<n
    x=[1 if 2*v.bit_count()<n else -1 for v in cube(n)]
    h=x[:]
    for i in range(n):
        for v in cube(n):
            if v>>i&1: continue
            u=v^(1<<i)
            h[v],h[u]=h[v]+h[u],h[v]-h[u]
    assert all(a==0 for v,a in enumerate(h) if v.bit_count()%2==0)
    assert sum(a*a for a in h)==N*N
    corr=[]
    for j in range(n+1):
        z=(1<<j)-1
        exact=sum(x[v]*x[v^z] for v in cube(n))
        walsh=sum(a*a*(-1)**((v&z).bit_count()) for v,a in enumerate(h))
        assert exact*N==walsh
        corr.append(exact)
    assert corr[0]==N and corr[n]==-N
    assert all(corr[j]+corr[n-j]==0 for j in range(n+1))
    assert all(corr[j]==corr[j+1] for j in range(1,n,2))
    assert (N-corr[1])==4*comb(n-1,n//2)
    # A fixed checkerboard orientation on the first two sites.
    gamma=Fraction(sum(a*a for v,a in enumerate(h) if v&3==3),2*N*N)
    assert gamma>0
    return str(gamma)


def restrictions(n):
    # Analyze which characters restrict identically at site 0 and fixed
    # parity of the remaining coordinates. Fix the sign at one point.
    masks=[v for v in cube(n) if v.bit_count()%2]
    rest=(1<<n)-2
    for parity in [0,1]:
        layer=[v for v in cube(n) if (v&rest).bit_count()%2==parity]
        keys=Counter()
        for m in masks:
            for sign in (0,1):
                key=tuple((sign+(m&v).bit_count())%2 for v in layer)
                keys[key]+=1
                dual=m^rest
                assert all((sign+(m&v).bit_count())%2==
                           (sign+parity+(dual&v).bit_count())%2 for v in layer)
        assert set(keys.values())=={2}
    # For each proposed character restriction, test the local contradictions
    # for unbalanced squares. In the active case three equal coefficient
    # sites produce a triangle of forced sign reversals. In the inactive
    # case cross pairs span the even flips, and a same-side pair exists.
    for m in masks:
        blocks=[[i for i in range(1,n) if m>>i&1==b] for b in [0,1]]
        if m&1:
            assert max(map(len,blocks))>=3
        else:
            assert min(map(len,blocks))>=1 and max(map(len,blocks))>=2
            reach={0}
            for i,j in product(*blocks):
                reach |= {x^(1<<i)^(1<<j) for x in reach}
            assert len(reach)==1<<(n-2)
    return 4*len(masks)


def projection_check(n):
    # Check the disjoint tie supports of the standard projectors.
    # At one data site, the only nontrivial local decision occurs on
    # a tie of the other n-1 signs. Opposite parities cannot both tie.
    rest=1<<(n-1)
    ties={i for i in range(rest) if 2*i.bit_count()==n-1}
    def decisions(x):
        return {x^w for w in ties}
    for h in range(1,n-1,2):
        assert not decisions(0)&decisions((1<<h)-1)
    return len(ties)


def graph():
    # All scalar gluing diagrams of the displayed form over F_5.
    count=0
    for a,b,c in product(range(1,5),repeat=3):
        # y=a*x, z=b*x, w=c*z, w=d*y
        d=c*b*pow(a,-1,5)%5
        def quotient(x,y,z,w):
            return (a*d*x-d*y-c*z+w)%5
        assert quotient(1,a,0,0)==quotient(0,0,1,c)==0
        assert quotient(1,0,b,0)==quotient(0,1,0,d)==0
        assert quotient(1,a,b,d*a)==0
        assert quotient(0,a,b,0)==-2*a*d%5!=0
        count+=1
    return count


if __name__=="__main__":
    print(json.dumps(dict(square_patterns=square(),
          exhaustions={n:clean(n) for n in [3,5]},
          binary_checkerboard_mass={n:binary(n) for n in range(3,16,2)},
          restrictions={n:restrictions(n) for n in [7,9,11]},
          standard_tie_counts={n:projection_check(n) for n in range(3,16,2)},
          scalar_diagrams_mod_five=graph()),indent=2))
