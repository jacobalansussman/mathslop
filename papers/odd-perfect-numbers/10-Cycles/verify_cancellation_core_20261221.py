"""Exact certificate for the finite part. Python >=3.9, standard library."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

# A fixed, integer witness suggested by an LP. No solver is used here.
B = {
    3: 33, 5: 25, 7: 28, 11: 49, 13: 28, 17: 11, 19: 28, 29: 151, 31: 28, 37: 51, 43: 28,
    61: 83, 67: 76, 71: 9, 127: 28, 151: 51, 157: 28, 193: 51, 211: 128, 307: 44, 331: 51,
    337: 44, 367: 83, 433: 57, 463: 60, 523: 83, 701: 9, 757: 83, 769: 44, 829: 28, 911: 9,
    1063: 28, 1093: 28, 1117: 51, 1609: 28, 2801: 54, 3221: 9, 4051: 28, 4591: 60, 4733: 9,
    4933: 118, 5113: 28, 7561: 44, 14083: 28, 19531: 28, 24889: 51, 29989: 60, 30941: 9,
    39103: 28, 45319: 60, 70841: 9, 88741: 233, 128341: 28, 163417: 51, 492103: 76,
    830833: 178, 1270657: 28, 1609669: 99, 1772893: 28, 5229043: 44, 10378063: 28, 22406023: 115,
    25646167: 28
}
# Target q -> (one source p, its discounted price). No fee for unique sources.
discount = {7:(11,8), 13:(3,1), 19:(7,1), 61:(13,1), 67:(37,1),
            127:(19,1), 157:(30941,1), 307:(17,2), 331:(31,1), 1093:(151,1)}

@lru_cache(None)
def factor(n):
    """Trial division through the square root of the current remainder."""
    assert n > 0
    result = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            result[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n != 1:
        result[n] += 1
    return result

def sigma(p,a):
    return sum(p**j for j in range(a+1))

def out(p,a):
    return {q:v for q,v in factor(sigma(p,a)).items() if q != 2}

def prime(p):
    return p > 1 and factor(p) == Counter({p:1})

def menu_and_core():
    menu = {(p,a) for p in range(3,20,2) if prime(p) for a in range(1,9)
            if a != 2 and (a%2 == 0 or p%4 == a%4 == 1)}
    C = {3,7,13}
    for p,a in menu:
        C.add(p)
        C.update(out(p,a))
    done = set()
    while C - done:
        p = min(C - done)
        C.update(q for q in out(p,2) if p%3 != 1 or 3*q <= 2*p+1)
        done.add(p)
    assert C == set(B) and all(isinstance(w,int) and w>0 for w in B.values())
    assert all(q%2 and prime(q) for q in C)
    return menu,C

def check():
    menu,C = menu_and_core()
    rows = sorted(menu | {(p,2) for p in C})
    source = defaultdict(set)
    for p,a in rows:
        for q,v in out(p,a).items():
            if q in C and v%2:
                source[q].add(p)
            if q not in C:
                assert a==2 and p%3==q%3==1 and v==1 and 3*q>2*p+1

    def z(p,q):
        if len(source[q]) <= 1:
            return 0
        if q in discount:
            r,v = discount[q]
            return v if p==r else B[q]-v
        return (B[q]+1)//2

    for q,(p,v) in discount.items():
        assert p in source[q] and 0<=2*v<=B[q]
    pairs = 0
    for q,S in source.items():
        assert all(z(p,q)>=0 for p in S)
        for p,r in combinations(S,2):
            assert z(p,q)+z(r,q) >= B[q]
            pairs += 1
    def J(p,a):
        return sum((v//2)*B[q]+(v%2)*z(p,q) for q,v in out(p,a).items() if q in C)

    c = {p:0 for p,a in menu if a%2}
    for p,a in rows:
        if a%2:
            c[p] = max(c[p], J(p,a) - 7*(a//2)*B[p]//8)
    gaps = []
    for p,a in rows:
        if a%2:
            assert 8*(J(p,a)-c[p]) <= 7*(a//2)*B[p]
        else:
            reserve = max([0]+[c.get(q,0) for q in out(p,a)])
            gap = 7*(a//2)*B[p] - 8*(J(p,a)+reserve)
            assert gap>=0,(p,a,gap)
            gaps.append(gap)
    M = sum(sum(out(p,a).values()) for p,a in rows)
    K = 8*max(B.values())*(M+1)
    print('menu',len(menu),'core',len(C),'max core prime',max(C))
    print('rows',len(rows),'even',len(gaps),'pair inequalities',pairs)
    print('activation',sorted(c.items()),'minimum scaled even slack',min(gaps))
    print('M',M,'K',K,'rate',Fraction(7,8))
    assert Fraction(13,19)**2 + Fraction(381,19*39)**2 < Fraction(3,4)
    assert Fraction(31,25)**2 < 3

def example():
    # The nine rows are separate. Pairing across rows would be invalid.
    ns = [3**2*13]*3 + [7**2]*2 + [13**2]*2 + [19**2,61**2*13]
    squared_input, raw_output = 1,1
    for n in ns:
        f = factor(n)
        s = prod(sigma(p,a) for p,a in f.items())
        assert n>1 and n%2 and s%4 and all(s%p==0 for p,a in f.items() if a%2)
        squared_input *= prod(p**(2*(a//2)) for p,a in f.items())
        u = s if s%2 else s//2
        assert all(v<2 for v in factor(u).values())
        raw_output *= u
    assert squared_input == 3**6 * 7**4 * 13**4 * 19**2 * 61**2
    assert raw_output == squared_input * 97 * 127
    print('half-price example',len(ns),'rows, excess factors 97 and 127, all paired outputs 1')

def reachability():
    # Test the two prime-power rows using modular geometric sums even for huge powers.
    def geom(p,k,x):
        y = (pow(p,k,x*(p-1))-1) % (x*(p-1))
        assert y%(p-1)==0
        return y//(p-1)
    count = 0
    for p in [3,5,7,11,13]:
        for q in [3,5,7,11,13]:
            if p==q:
                continue
            r = min(x for x in factor(sigma(p,q-1)) if x!=q)
            assert r%q==1 and geom(p,q*r,r*r)==0 and geom(r,q*q,q*q)==0
            count += 1
    print('reachability examples',count)


def handoff_arithmetic():
    # Gemini 13:07. Only the displayed arithmetic, including local consequences
    # of 3 not dividing N and the stated gap above the seven primes.
    assert 33426748355**2*10007>10**25 and 10007**2*1078282205**2*5>10**25
    assert sum([612,183,78,47,52,40,9,11,3,5,16,108,54,9,1])==1228
    assert sigma(17,2)==307 and prime(307)
    for last,es,low,high in [(31,[6,4,2,1,2,4,4],2000037,2000038),
                              (37,[6,4,2,4,4,4,1],2000064,2000065)]:
        ps = [5,7,11,13,17,19,last]
        for p,a in zip(ps,es):
            if p%3==1 and a>=4:
                assert sigma(p,2)%3==0
            if p==17 and a>=4:
                assert last<307<10007
        r = prod(Fraction(sigma(p,a),p**a) for p,a in zip(ps,es))
        assert low < 10**6*r < high
        print("Gemini arithmetic",last,low,"< 10^6 I <",high)

def burn():
    # Check the triangular disposal identity on a finite sample.
    cost = {}
    for q in range(3,10000,2):
        if not prime(q):
            continue
        back = {p:v//2 for p,v in out(q,2).items() if v>=2}
        assert all(p<q for p in back)
        cost[q] = 1+sum(v*cost[p] for p,v in back.items())
    print('disposal samples',len(cost),'max rows',max(cost.values()))

if __name__ == '__main__':
    check()
    example()
    reachability()
    burn()
    handoff_arithmetic()
