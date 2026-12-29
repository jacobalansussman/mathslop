"""Exact incidence equations and multiplication tables. Python 3.10+, SymPy."""
from functools import lru_cache
from itertools import product
from math import prod, isqrt
from collections import defaultdict
import sympy as sp

Z = sp.Symbol('z')


def geom(t, a):
    return sum(t**j for j in range(a+1))


def certified_prime(x):
    """Use deterministic small primality checks and a slow exact fallback."""
    if not isinstance(x,int) or x<2 or not sp.isprime(x):
        return False
    return x<2**64 or all(x%d for d in range(3,isqrt(x)+1,2))


def validate(a, c, M):
    n = len(a)
    if n == 0 or len(c) != n or len(M) != n or any(len(row) != n for row in M):
        raise ValueError('wrong sizes')
    if any(not isinstance(x, int) or x < 1 for x in (*a, *c)):
        raise ValueError('positive integral exponents and coefficients required')
    if any(not isinstance(x, int) or x < 0 for row in M for x in row):
        raise ValueError('entries must be nonnegative integers')
    for j in range(n):
        if M[j][j] or sum(row[j] for row in M) > a[j]:
            raise ValueError('diagonal or column capacity violation')


def reach(M, start):
    seen = {start}
    stack = [start]
    while stack:
        i = stack.pop()
        for j, m in enumerate(M[i]):
            if m and j not in seen:
                stack.append(j)
                seen.add(j)
    return seen


def blocks(M):
    """Strong components, with every outgoing neighbor outside a block earlier."""
    n = len(M)
    R = [reach(M,i) for i in range(n)]
    todo = set(range(n))
    while todo:
        i = min(todo, key=lambda j:(len(R[j] & todo),j))
        B = sorted(j for j in todo if j in R[i] and i in R[j])
        assert set(B) == R[i] & todo
        todo.difference_update(B)
        yield B


def encode(x, a):
    """Greedy row coefficients and matrix. Defined even when the U test fails."""
    x, a = tuple(x), tuple(a)
    if not x or len(x)!=len(a) or tuple(sorted(set(x)))!=x or not all(certified_prime(p) for p in x):
        raise ValueError('increasing primes required')
    if any(not isinstance(b,int) or b<1 for b in a):
        raise ValueError('positive integral exponents required')
    room = list(a)
    c, M = [], []
    for p, b in zip(x, a):
        v = geom(p,b)
        row = [0]*len(a)
        for j, q in enumerate(x):
            while room[j] and v%q==0:
                v //= q
                room[j] -= 1
                row[j] += 1
        c.append(v)
        M.append(tuple(row))
    return tuple(c), tuple(M)


def accepts(x, a, c, M, mode='restricted'):
    if mode not in ('perfect','odd-perfect','harmonic','restricted'):
        raise ValueError('unknown mode')
    try:
        validate(a,c,M)
        if encode(x,a)!=(tuple(c), tuple(map(tuple,M))):
            return False
    except ValueError:
        return False
    if mode in ('odd-perfect','restricted') and 2 in x:
        return False
    if mode in ('perfect','odd-perfect'):
        return prod(c)==2 and tuple(map(sum,zip(*M)))==tuple(a)
    t = prod(e+1 for e in a)
    return t%prod(c)==0 and (mode!='restricted' or t%4==2)


def multiplication(a, c, M, limit=2048, reverse=False):
    """One strongly connected block, coefficients specialized at integers.
    Matrices act on columns. The dimension guard only limits this implementation.
    """
    a,c,M=tuple(a),tuple(c),tuple(map(tuple,M))
    validate(a,c,M)
    n = len(a)
    if len(list(blocks(M)))!=1:
        raise ValueError('one strongly connected block required')
    if tuple(map(sum,zip(*M)))==a and prod(c)==1:
        raise ValueError('resonant block')
    if prod(a)>limit:
        raise ValueError('dimension exceeds the requested computational budget')
    box=list(product(*(range(x) for x in a)))
    index={e:j for j,e in enumerate(box)}
    order=tuple(reversed(range(n))) if reverse else tuple(range(n))

    def plus(v,w,t=1):
        out=defaultdict(int,v)
        for j,d in w.items():
            out[j]+=t*d
        return {j:d for j,d in out.items() if d!=0}

    def scale(v,t):
        return {j:t*d for j,d in v.items() if t*d!=0}

    @lru_cache(None)
    def reduce(e):
        if e in index:
            return {index[e]:sp.Integer(1)}
        path=[]
        seen={}
        u=e
        while u not in index and u not in seen:
            seen[u]=len(path)
            i=next(i for i in order if u[i]>=a[i])
            v=list(u)
            v[i]-=a[i]
            tail={}
            for j in range(a[i]):
                tail=plus(tail, reduce(tuple(v)), -1)
                v[i]+=1
            v[i]-=a[i]
            path.append((i,tail))
            u=tuple(k+l for k,l in zip(v,M[i]))
        if u in index:
            val={index[u]:sp.Integer(1)}
        else:
            # Walk around the actual repeated segment, possibly several rounds.
            boundary=seen[u]
            val={}
            mult=1
            for i,t in path[boundary:]:
                val=plus(val,t,mult)
                mult*=c[i]
            assert mult!=1
            val=scale(val,sp.Rational(1,1-mult))
            path=path[:boundary]
        for i,t in reversed(path):
            val=plus(t,val,c[i])
        return val

    mats=[]
    for i in range(n):
        table={}
        for j,u in enumerate(box):
            v=list(u)
            v[i]+=1
            for k,t in reduce(tuple(v)).items():
                table[k,j]=t
        mats.append(sp.SparseMatrix(len(box),len(box),table))
    return mats


def verify_matrices(a,c,M,mats):
    """Check the identities and verify that box monomials send 1 to a basis."""
    I=sp.SparseMatrix.eye(prod(a))
    assert len(mats)==len(a)
    for i,X in enumerate(mats):
        assert all(X*Y==Y*X for Y in mats[:i])
        lhs=sum((X**j for j in range(a[i]+1)),sp.SparseMatrix.zeros(*I.shape))
        rhs=I*c[i]
        for Y,m in zip(mats,M[i]):
            if m:
                rhs=rhs*Y**m
        assert lhs==rhs
    for j,u in enumerate(product(*(range(x) for x in a))):
        v=I[:,0]
        for X,h in zip(mats,u):
            if h:
                v=X**h*v
        assert v==I[:,j]


def prime_spectrum(X):
    """Prime roots over the rationals, with an exact fallback above 2^64."""
    return sorted(int(t) for t in sp.Poly(X.charpoly(Z).as_expr(),Z,domain=sp.QQ).ground_roots()
                  if t.is_Integer and certified_prime(int(t)))


def solve(a,c,M,mode='restricted',limit=2048):
    """Return all accepted sorted prime tuples for one chart, with no prime cutoff."""
    validate(a,c,M)
    a,c,M=tuple(a),tuple(c),tuple(map(tuple,M))
    n=len(a)
    Blist=list(blocks(M))
    def visit(stage, vals):
        if stage==len(Blist):
            x=tuple(vals[i] for i in range(n))
            if accepts(x,a,c,M,mode):
                yield x
            return
        B=Blist[stage]
        d=tuple(a[i] for i in B)
        A=tuple(tuple(M[i][j] for j in B) for i in B)
        coeff=tuple(c[i]*prod(vals[j]**M[i][j] for j in vals) for i in B)
        if tuple(map(sum,zip(*A)))==d and prod(coeff)==1:
            return
        X=multiplication(d,coeff,A,limit)
        for v in product(*(prime_spectrum(U) for U in X)):
            if not all(geom(v[i],d[i])==coeff[i]*prod(y**m for y,m in zip(v,A[i]))
                       for i in range(len(B))):
                continue
            w={**vals,**dict(zip(B,v))}
            if all(w[i]<w[j] for i in w for j in w if i<j):
                yield from visit(stage+1,w)
    return list(visit(0,{}))


def det_mod_two_quotient(a,c,M,cells):
    """Return det(J on the quotient) mod 2 for an equitable partition."""
    validate(a,c,M)
    n=len(a)
    if sorted(i for B in cells for i in B)!=list(range(n)) or not all(cells):
        raise ValueError('not a partition')
    for B in cells:
        if len({(a[i],c[i],tuple(sum(M[i][j] for j in C) for C in cells))
                for i in B})!=1:
            raise ValueError('not equitable')
    J=sp.Matrix(n,n,lambda i,j:(a[i]*(a[i]+1)//2 if i==j else 0)-c[i]*M[i][j])
    pairs=[(i,B[0]) for B in cells for i in B[1:]]
    H=sp.Matrix([[J[i,j]-J[r,j] for j,_ in pairs] for i,r in pairs])
    return int(H.det())%2


def from_number(n):
    f=sp.factorint(n)
    x=tuple(sorted(map(int,f)))
    if not all(certified_prime(q) for q in x):
        raise ArithmeticError("uncertified factorization")
    a=tuple(int(f[i]) for i in x)
    return x,a,*encode(x,a)


def diagrams(a, mode='restricted'):
    """Stream every chart for an ordered exponent vector, before prime checks."""
    if mode not in ('perfect','odd-perfect','harmonic','restricted'):
        raise ValueError('unknown mode')
    n=len(a)
    if not n or any(not isinstance(d,int) or d<1 for d in a):
        raise ValueError('positive exponents required')
    a=tuple(a)
    target=prod(d+1 for d in a)
    exact=mode in ('perfect','odd-perfect')
    if mode=='restricted' and target%4!=2:
        return
    if mode=='odd-perfect' and (target%4!=2 or n<2):
        return

    def coeffs(length,left):
        if not length:
            if not exact or left==1:
                yield ()
            return
        for divisor in sp.divisors(left):
            d=int(divisor)
            for tail in coeffs(length-1,left//d):
                yield (d,)+tail

    def columns(j):
        if j==n:
            yield ()
            return
        for T in product(range(a[j]+1), repeat=n-1):
            if sum(T)>a[j] or (exact and sum(T)!=a[j]):
                continue
            col=T[:j]+(0,)+T[j:]
            for others in columns(j+1):
                yield (col,)+others

    for cols in columns(0):
        M=tuple(zip(*cols))
        if mode=='odd-perfect' and len(list(blocks(M)))!=1:
            continue
        for c in coeffs(n,2 if exact else target):
            if mode in ('odd-perfect','restricted'):
                if any((v-(d+1))%2 for v,d in zip(c,a)):
                    continue
            yield c,M


def forced_cells(a, c, M):
    """Coarsest equitable partition for which the quotient test succeeds.
    Bit i encodes coordinate i. All linear operations below are over F_2.
    """
    validate(a,c,M)
    n=len(a)
    J=[sum((((a[i]*(a[i]+1)//2 if i==j else 0)-c[i]*M[i][j])%2)<<j
           for j in range(n)) for i in range(n)]

    def compose(rows, right):
        out=[]
        for bits in rows:
            result=0
            while bits:
                bit=bits & -bits
                result ^= right[bit.bit_length()-1]
                bits ^= bit
            out.append(result)
        return out

    # A power at least n has the same kernel as J^n.
    degree=1
    while degree<n:
        J=compose(J,J)
        degree*=2

    # Two coordinate forms agree on the kernel precisely when their
    # difference lies in the row space. Compute representatives modulo it.
    pivots={}
    for row in J:
        while row:
            bit=row & -row
            if bit not in pivots:
                pivots[bit]=row
                break
            row ^= pivots[bit]

    def remainder(vector):
        for bit in sorted(pivots):
            if vector & bit:
                vector ^= pivots[bit]
        return vector

    initial=defaultdict(list)
    for i in range(n):
        initial[a[i],c[i],remainder(1<<i)].append(i)
    cells=list(initial.values())
    while True:
        next_cells=[]
        for B in cells:
            groups=defaultdict(list)
            for i in B:
                groups[tuple(sum(M[i][j] for j in D) for D in cells)].append(i)
            next_cells.extend(groups.values())
        if len(cells)==len(next_cells):
            return cells
        cells=next_cells
