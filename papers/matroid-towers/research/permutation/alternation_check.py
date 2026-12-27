"""Finite checks for the integer and packet arguments. Python 3.9+."""
from math import factorial,prod
from itertools import permutations, combinations, product
from random import Random

rng=Random(27122026)
def sign(word):
    return (-1)**sum(x>y for x,y in combinations(word,2))

def det(A):
    n=len(A)
    return sum(sign(p)*prod(A[i][j] for i,j in enumerate(p))
               for p in permutations(range(n)))

def split_tests():
    tests=0
    for d in range(1,4):
        for extra in (0,1):
            for trial in range(15):
                # Positions in column blocks can refer to repeated original columns.
                n=2*d
                m=d+extra
                X=[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)]
                cols=[rng.randrange(n) for _ in range(n)] if trial%2 else list(range(n))
                A=[[r[j] for j in cols] for r in X]
                left=[r[:m]+[0]*(n-m) if i<d else r for i,r in enumerate(A)]
                target=det(left)
                def minor(rows,indices):
                    return det([[A[i][j] for j in indices] for i in rows])
                top=list(range(d))
                bot=list(range(d,n))
                if extra:
                    shuffle=sum((-1)**i*minor(top,[j for j in range(m) if j!=i])
                                *minor(bot,[i]+list(range(m,n))) for i in range(m))
                    assert target==(-1)**d*shuffle
                else:
                    assert target==minor(top,top)*minor(bot,bot)
                out=0
                for r in range(d+1):
                    # r rows supported on the right, d-r full top rows
                    subtotal=0
                    for fixed in combinations(top,r):
                        other=[i for i in range(n) if i not in fixed]
                        for J in combinations(range(m,n),r):
                            rest=[j for j in range(n) if j not in J]
                            subtotal+=((-1)**(sum(fixed)+sum(J)+r)
                                       *minor(fixed,J)*minor(other,rest))
                    if r==d:
                        assert subtotal==(0 if extra else minor(top,bot)*minor(bot,top))
                    out+=subtotal
                assert target==out
                tests+=1
    print("integer Laplace expansions and swaps/shuffles",tests)

def tableaux(r,g):
    def grow(counts,w):
        if len(w)==r*g:
            yield w
            return
        for i,c in enumerate(counts):
            if c<g and (not i or counts[i-1]>c):
                nxt=list(counts)
                nxt[i]+=1
                yield from grow(nxt,w+(i,))
    yield from grow([0]*r,())

def check_rectangles():
    for r,g in [(2,5),(3,3),(4,2),(3,2),(1,4)]:
        words=list(tableaux(r,g))
        assert words==sorted(words)
        assert len(words)*prod(factorial(g+i) for i in range(r))==(
            factorial(r*g)*prod(factorial(i) for i in range(r)))
        for i,w in enumerate(words):
            positions=[[j for j,x in enumerate(w) if x==a] for a in range(r)]
            blocks=list(zip(*positions))
            assert all(tuple(sorted(block))==block for block in blocks)
            for j,v in enumerate(words[:i+1]):
                signs=1
                for block in blocks:
                    vals=[v[k] for k in block]
                    signs*=sign(vals) if len(set(vals))==r else 0
                assert signs==(1 if i==j else 0)
                assert signs%2==(i==j)
        print("triangular rectangle",r,g,"pivots",len(words))
    # Verify cancellation with repeated column letters, independent of entries.
    for r in range(2,5):
        X=[[rng.randrange(-5,6) for _ in range(r)] for _ in range(r)]
        for letters in product(range(r),repeat=r):
            a=sum(sign(p)*prod(X[p[i]][letters[i]] for i in range(r))
                  for p in permutations(range(r)))
            assert a==(sign(letters)*det(X) if len(set(letters))==r else 0)
    print("alternation with repeated letters through size four passed")

def inverse(p):
    return {y:x for x,y in p.items()}

def compose(a,b):
    return {x:a[b[x]] for x in b}

def packets():
    tests=0
    for bound,p in [(2,3),(3,5),(4,5),(5,7)]:
        for b in range(1,bound+1):
            for _ in range(10):
                labels=list(product(range(2*p-1),range(b)))
                def lift(support):
                    a={}
                    for i in range(2*p-1):
                        j=support[(support.index(i)+1)%p] if i in support else i
                        perm=rng.sample(range(b),b)
                        for t in range(b):
                            a[i,t]=(j,perm[t])
                    g={x:x for x in labels}
                    for _ in range(factorial(bound)):
                        g=compose(g,a)
                    assert all(g[x]==x for x in labels if x[0] not in support)
                    return g
                left=lift(list(range(p)))
                right=lift([0]+list(range(p,2*p-1)))
                comm=compose(compose(left,right),compose(inverse(left),inverse(right)))
                target={x:x for x in labels}
                for t in range(b):
                    x=(0,t)
                    assert left[x][0] and right[x][0]
                    target[x]=left[x]
                    target[left[x]]=right[x]
                    target[right[x]]=x
                assert comm==target
                tests+=1
    print("twisted packet commutators",tests)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    split_tests()
    check_rectangles()
    packets()

