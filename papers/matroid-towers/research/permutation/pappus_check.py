"""Check the skew representation and the short four-bracket certificate.
Everything is done with integers, including Gaussian elimination over Q(i).
"""
from itertools import combinations, permutations
from collections import Counter
from math import factorial

E = tuple(range(1,10))
bad = {123,456,157,247,168,348,269,359}
pivots = (126,127,345,789)
def digits(x):
    return tuple(map(int,str(x)))

def label(v):
    return int(''.join(map(str,sorted(v))))

def parity(v):
    return (-1)**sum(i>j for i,j in combinations(v,2))

def conj(a):
    return (a[0],-a[1])

def add(a,b):
    return (a[0]+b[0],a[1]+b[1])

def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def neg(a):
    return (-a[0],-a[1])

def matrix(q):
    # a+bi+cj+dk -> ((a+bi,c+di),(-c+di,a-bi))
    z,w = q[:2],q[2:]
    return ((z,w),(neg(conj(w)),conj(z)))

def rank(A):
    pivots = {}
    for row in A:
        row=list(row)
        while any(v!=(0,0) for v in row):
            i=next(j for j,x in enumerate(row) if x!=(0,0))
            if i not in pivots:
                pivots[i]=row
                break
            r=pivots[i]
            row=[add(mul(x,r[i]),neg(mul(y,row[i]))) for x,y in zip(row,r)]
    return len(pivots)

def rank_q(cols):
    A=[]
    for j in range(3):
        for line in range(2):
            A.append([a for col in cols for a in matrix(col[j])[line]])
    r=rank(A)
    assert r%2==0
    return r//2

def check_rep():
    O=(0,0,0,0)
    U=(1,0,0,0)
    I=(0,1,0,0)
    J=(0,0,1,0)
    K=(0,0,0,1)
    # 9 has been doubled to remove denominators.
    cols=[(U,O,O),(U,O,U),(U,O,I),(O,U,O),(O,U,U),(O,U,J),
          (U,U,U),(U,K,I),((2,0,0,0),(1,-1,1,1),(1,1,1,1))]
    for S in combinations(E,2):
        assert rank_q([cols[i-1] for i in S])==2
    seen={label(S) for S in combinations(E,3) if rank_q([cols[i-1] for i in S])<3}
    print("quaternion dependent triples",sorted(seen))
    assert seen==bad
    assert all(any({u,v}<=set(digits(t)) for t in bad) or
               any(all(label(z) not in bad for z in combinations(c,3))
                   for c in combinations(E,4) if {u,v}<=set(c)) for u,v in combinations(E,2))

# Formula for the shuffle:
# sum (-1)^i [L without L_i] [L_i followed by K].
def shuffle(L,K):
    v=Counter()
    for i,x in enumerate(L):
        if x in K:
            continue
        A=L[:i]+L[i+1:]
        B=(x,)+K
        v[tuple(sorted((label(A),label(B))))]+=(-1)**i*parity(A)*parity(B)
    return {pair:c for pair,c in v.items() if c}

chain=[
(1,126,178,279,345),(-1,128,167,279,345),
(1,128,147,279,356),(1,128,147,235,679),
(-1,147,189,235,267),(-1,145,189,237,267),
(-1,146,189,237,257),(-1,148,169,237,257),
(-1,137,169,248,257),(1,137,169,245,278),
(-1,126,137,278,459),(1,126,179,278,345)]

def check_certificate():
    covered={t for t in bad if any(len(set(digits(t))&set(digits(b)))==2 for b in pivots)}
    assert covered==bad
    rules=[(L,K,shuffle(L,K)) for L in combinations(E,4) for K in combinations(E,2)]
    def valid(s,t,extra):
        for L,K,v in rules:
            small=Counter()
            for (a,b),c in v.items():
                if a not in bad and b not in bad:
                    small[tuple(sorted((a,b)+extra))]+=c
            if small==t or small==Counter({u:-x for u,x in t.items()}):
                return L,K,sorted({x for pair in v for x in pair if x in bad})
        raise AssertionError(s)
    for i,(A,B) in enumerate(zip(chain,chain[1:])):
        extra=tuple(sorted(set(A[1:])&set(B[1:])))
        assert len(extra)==2
        answer=valid(i,Counter({A[1:]:A[0], B[1:]:-B[0]}),extra)
        print(i+1,*answer)
    answer=valid(12,Counter({pivots:1,chain[0][1:]:-1,chain[-1][1:]:1}),(126,345))
    print(12,*answer)
    print("base",(4**4*2**2*3**6)**(1/12))

if __name__=='__main__':
    assert __debug__
    check_rep()
    check_certificate()

