"""Binary five-site examples, exact integer multiplicities, no external packages."""
from collections import defaultdict
from itertools import permutations
from math import lcm
from fractions import Fraction
import json
n=5
N=2**n
points=range(N)
def orbit(f):
    tables=set()
    for p in permutations(range(n)):
        pi=[sum((i>>j&1)<<p[j] for j in range(n)) for i in points]
        for z in points:
            tables.add(sum(((f>>(x^z))&1)<<i for i,x in enumerate(pi)))
    assert all(all(((g>>i^g>>(N-1-i))&1)==1 for i in points) for g in tables)
    return tables


def decoder(tables):
    characters=[]
    for mask in points:
        if mask.bit_count()%2:
            f=sum(1<<v for v in points if (v&mask).bit_count()%2==0)
            characters.extend([f,f^((1<<N)-1)])
    pairs=[]
    for f in tables:
        err=min((f^g).bit_count() for g in characters)
        nearest=[g for g in characters if (f^g).bit_count()==err]
        assert len(nearest)==1 and err==2
        pairs.append((f,nearest[0]))
    tests=0
    for i in range(n):
        for bit in [0,1]:
            H=sum(1<<v for v in points if (v>>i&1)==bit)
            L=sum(1<<v for v in points if (v & ~(1<<i)).bit_count()%2==bit)
            for f,g in pairs:
                assert ((f^g)&H).bit_count()==1
                assert ((f^g)&L).bit_count()<=2
                for a,b in pairs:
                    if (f&H)&~a==0:
                        assert (g&H)&~b==0
                    if (f^a)&L==0:
                        assert (g^b)&L==0
                    tests+=1
    return dict(decoded=len(set(g for f,g in pairs)),errors_per_table=2,
                slice_comparisons=tests)


def check(data):
    orbits=[(orbit(f),w) for f,w in data]
    denominator=lcm(*(len(o) for o,w in orbits))
    mu={f:w*denominator//len(o) for o,w in orbits for f in o}
    assert len(mu)==sum(len(o) for o,w in orbits)
    W=sum(mu.values())
    def bit(f,x):return f>>x&1
    assert sum(w*bit(f,0) for f,w in mu.items())==W//2
    differences=[]
    for j in range(n+1):
        v=(1<<j)-1
        count=sum(w*(bit(f,0)!=bit(f,v)) for f,w in mu.items())
        goal=sum((x.bit_count()<=2)!=((x^v).bit_count()<=2) for x in points)
        assert count*N==goal*W
        differences.append(str(Fraction(count,W)))
    # Restrict on the odd-rest layer at site zero.
    odd=sum(1<<x for x in points if (x>>1).bit_count()%2==1)
    classes=defaultdict(dict)
    for f,w in mu.items():
        classes[f&odd][f]=w
    discrepancy={}
    defects=[]
    for k,part in classes.items():
        counts=[sum(w*bit(f,t) for f,w in part.items()) for t in [0,1]]
        if counts[0]!=counts[1]:
            discrepancy[hex(k)]=[str(Fraction(v,W)) for v in counts]
        even_pts=[s for s in range(0,N,2) if (s>>1).bit_count()%2==0]
        for ix in range(1,1<<len(even_pts)):
            mask=sum(1<<v for i,v in enumerate(even_pts) if ix>>i&1)
            delta=sum(w*(bit(f,1)-bit(f,0)) for f,w in part.items() if f&mask==mask)
            if delta>0: defects.append([hex(k),hex(mask),str(Fraction(delta,W))])
    return dict(decoding=decoder(mu) if len(mu)==192 else None,orbit_sizes=[len(o) for o,w in orbits],table_count=len(mu),
                disagreements=differences,classes=len(classes),
                unequal=len(discrepancy),first_unequal=next(iter(sorted(discrepancy.items())),None),
                defects=len(defects),first_defect=next(iter(sorted(defects)),None))


if __name__=="__main__":
    example1=check([(0x33fff,40),(0x69969669,9),(0xffff,15)])
    example2=check([(0x17fff,5),(0x16696997,1)])
    assert (example1["unequal"],example1["defects"])==(66,192)
    assert (example2["unequal"],example2["defects"])==(0,0)
    print(json.dumps(dict(first=example1,second=example2),indent=2))
