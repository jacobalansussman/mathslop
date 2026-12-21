"""Exact tests for Recursive-exterior-2026-12-21.md. Python 3.10+, SymPy."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import prod, log2
import sympy as sp

if not __debug__:
    raise RuntimeError('Keep assertions enabled')


def hist(p, k, whole=False, s_zero=False):
    # Counter maps fiber size to number of nonempty fibers of that size.
    if k == 0:
        return Counter({1: 1})
    simple = (p-1 if whole or s_zero else p-3)//2
    h = Counter({2: simple*p**(k-1)})
    if whole or not s_zero:
        if k == 1:
            h[1] += 1
        else:
            for size, num in hist(p, k-2, True).items():
                h[p*size] += num
    return h


def price(h):
    # Only for printing. All histogram comparisons are exact.
    return 1.5*log2(sum(c*n**(2/3) for n,c in h.items()))


def test_fibers(p,q,r,n,m,i,j,k):
    F = p*p+p+1
    c, rem = divmod(F, q**i*r**j)
    assert not rem and c%q and c%r and (q-1)%p and (r-1)%p
    assert all(sp.isprime(z) for z in (p,q,r))
    s = (1 - ((pow(c,p-1,p*p)-1)//p)*pow(p-1,-1,p))%p
    M = p**k
    seen, sizes = set(), Counter()
    for t in range(M):
        Q = q%p + p*t
        R, w = r%p, p
        for _ in range(k):
            z, rem = divmod(c*Q**i*R**j - F, w)
            assert not rem
            R += w*((-z*pow(c*Q**i*j*R**(j-1),-1,p))%p)
            w *= p
        assert (c*Q**i*R**j-F)%w==0 and R not in seen
        seen.add(R)
        A,rem = divmod((Q**n-1)//(Q-1),p)
        B,rem2 = divmod((R**m-1)//(R-1),p)
        assert rem == rem2 == 0
        if (A*B)%p:
            key = F*A*B*pow(2*Q**(n-1)*R**(m-1),-1,M)%M
            sizes[key] += 1
    h = Counter(sizes.values())
    assert h == hist(p,k,s_zero=(s==0))
    assert sum(sizes.values())==(p-2+(s==0))*p**(k-1)
    print('p,k,c',p,k,c,'hist',sorted(h.items()),'outputs',len(sizes),
          'cost~%.6f'%price(h))
    return sum(sizes.values())


def matrices(a, E, C):
    # Use only integer normal forms, no external polynomial solver.
    d = len(a)
    E = tuple(tuple(row) for row in E)
    box = list(product(*(range(t) for t in a)))
    rounds = set()

    def step(v,i):
        return tuple(x+inc-(a[i] if i==j else 0)
                     for j,(x,inc) in enumerate(zip(v,E[i])))

    def lower(v,i):
        for b in range(a[i]):
            yield tuple(x-(a[i]-b if j==i else 0) for j,x in enumerate(v))

    @lru_cache(None)
    def reduce(v):
        # Expand into stable basis coordinates. A repeated state admits
        # a one-firing-per-vertex round, with top coefficient 2.
        x = v
        used = set()
        low = Counter()
        coeff = 1
        while x not in used:
            used.add(x)
            i = next((j for j in range(d) if x[j]>=a[j]),None)
            if i is None:
                low[x] += coeff
                break
            for z in lower(x,i):
                low[z] -= coeff
            coeff *= C[i]
            x = step(x,i)
        else:
            assert prod(C)==2
            rounds.add(x)
            for order in permutations(range(d)):
                z = x
                part, scale = Counter(), coeff
                for i in order:
                    if z[i] < a[i]:
                        break
                    for w in lower(z,i):
                        part[w] += scale
                    scale *= C[i]
                    z = step(z,i)
                else:
                    assert z == x and scale==2*coeff
                    low.update(part)
                    break
            else:
                raise AssertionError('Missing legal round')
        ans = Counter()
        for z,mult in low.items():
            if not mult:
                continue
            if all(t<b for t,b in zip(z,a)):
                ans[z] += mult
            else:
                for w,c in reduce(z):
                    ans[w] += mult*c
        return tuple((z,c) for z,c in ans.items() if c)

    A = []
    for i in range(d):
        cols = []
        for v in box:
            nf = dict(reduce(tuple(x+(j==i) for j,x in enumerate(v))))
            cols.append([nf.get(z,0) for z in box])
        A.append(sp.Matrix(cols).T)
    I = sp.eye(len(box))
    assert all(X*Y==Y*X for X in A for Y in A)
    for i,X in enumerate(A):
        rhs = C[i]*I
        for j,Y in enumerate(A):
            rhs = rhs * Y**E[i][j]
        assert sum((X**b for b in range(a[i]+1)),0*I)==rhs
    return A, len(rounds)


def test_networks():
    # A real deficient exterior with a cycle and one output prime 97.
    xs = (3,13,61)
    E = ((0,1,0),(1,0,1),(1,1,0))
    C = (1,1,97)
    M = prod(xs)**2
    sigma = prod(x*x+x+1 for x in xs)
    assert sp.Rational(sigma,M) == sp.Rational(97,61)
    inv = (2*sp.eye(3)-sp.Matrix(E).T).inv()
    tau, t = inv*sp.Matrix([2]*3), inv*sp.ones(3,1)
    assert list(tau)==[6,6,4] and list(t)==[3,3,2]
    A, it = matrices((2,2,2),E,C)
    assert it==0
    roots = [sorted(X.charpoly().as_poly().ground_roots().keys()) for X in A]
    for x,rs in zip(xs,roots):
        assert x in rs
    print('open graph M',M,'U,D',97,61,'tau',list(tau),'t',list(t),'integer candidates',roots)
    # Even perfect number as a control for the closed reduction.
    A, it = matrices((4,1),((0,1),(4,0)),(1,2))
    assert it and 2 in A[0].charpoly().as_poly().ground_roots()
    assert 31 in A[1].charpoly().as_poly().ground_roots()
    print('closed control',A[0].charpoly().as_expr(),'round states',it)
    count, total = 0,0
    for a in [(2,2,1),(4,2,1),(2,2,5),(2,2,2,1)]:
        d=len(a)
        columns = [[v for v in product(range(b+1),repeat=d)
                    if sum(v)==b and v[j]==0] for j,b in enumerate(a)]
        tested=0
        for col in product(*columns):
            E = sp.Matrix(col).T
            reach = (E+sp.eye(d))**(d-1)
            if min(reach)==0:
                continue
            A,it = matrices(a,E.tolist(),[1]*(d-1)+[2])
            assert it>0
            tested+=1
            total+=it
        print('shape',a,'strong networks',tested)
        count+=tested
    print('closed networks excluding control',count,'total round states',total)


def square_walk():
    # Exhaust all permitted transition counts for the transient states.
    # Missing slots end at once or go to inert states of lifetime one.
    def solve(E):
        K = 2*sp.eye(len(E))-sp.Matrix(E).T
        return list(K.inv()*sp.Matrix([4-sum(col) for col in zip(*E)]))
    # 3 plus two split bases, no 13. The larger receives at most one
    # from the smaller. Overcount by allowing two from larger to smaller.
    bound = max(max(solve([[0,0,0],[1,0,a],[1,b,0]]))
                for a in range(2) for b in range(3))
    assert bound == sp.Rational(11,2)
    # 3, 13 and another split base different from 61.
    other = max(max(solve([[0,1,0],[1,0,0],[1,b,0]]))
                for b in range(2))
    assert other == 4
    peak = solve([[0,1,0],[1,0,1],[1,1,0]])
    assert peak == [7,7,5] and 61**2+61+1 == 3*13*97
    print('square walk ceilings',bound,other,peak,'last emitting node',peak[-1])


def main():
    print('SymPy',sp.__version__)
    data=[(13,3,61,3,3,1,1,4),(109,3,7,27,27,1,1,2),
          (281,109,727,7,7,1,1,2),(419,13,13537,11,11,1,1,1),
          (653,7,19,163,163,1,2,1),(1667,13,16453,49,49,2,1,1)]
    print('raw pairs',sum(test_fibers(*args[:-1],k) for args in data
                          for k in range(1,args[-1]+1)))
    # Synthetic nondegenerate quadratic reductions, including s=0.
    checks=0
    for p in (7,11,13,17):
        for k in range(1,5):
            for s in (0,1):
                counts=Counter((t*(s-t)+p*t**3)%(p**k)
                               for t in range(p**k) if t%p not in {0,s})
                assert Counter(counts.values())==hist(p,k,s_zero=(s==0))
                checks+=1
    print('synthetic histograms',checks)
    test_networks()
    square_walk()
    print('PASS')


if __name__=='__main__':
    main()
