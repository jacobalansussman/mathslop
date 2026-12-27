"""Finite checks for What a filtration loses in matroid tensor powers.

Run with Python 3.9 or later, without -O. Vector spaces are over F_2.
The tests check identities and examples, not the general implication.
"""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
from collections import Counter
from random import Random

def span(vectors):
    out={0}
    for v in vectors:
        if v not in out:
            out |= {x^v for x in out}
    return frozenset(out)

def dim(space):
    assert len(space) & (len(space)-1)==0
    return len(space).bit_length()-1

def union_span(spaces):
    return span(v for space in spaces for v in space)

def subspaces(n):
    found={span([])}
    agenda=list(found)
    while agenda:
        w=agenda.pop()
        for v in range(1,1<<n):
            if v not in w:
                u=span((*w,v))
                if u not in found:
                    found.add(u)
                    agenda.append(u)
    return sorted(found,key=lambda w:(len(w),tuple(sorted(w))))

def check_cuts():
    # Column 0 requested, columns 1 and 2 forbidden.
    spaces=subspaces(3)
    signs=Counter()
    for x,a,b,c in product(spaces,repeat=4):
        def cut(cols):
            whole=union_span(cols)
            bottom=union_span(u&x for u in cols)
            top=union_span((*cols,x))
            meet=whole&x
            return (dim(whole),dim(bottom),dim(top)-dim(x),meet,bottom)
        T=cut([a,b,c])
        Z=cut([b,c])
        loss=(T[0]-Z[0])-(T[1]-Z[1])-(T[2]-Z[2])
        # induced inclusion on I_Z -> I_T modulo the lower column sums
        ker=dim(Z[3]&T[4])-dim(Z[4])
        coker=dim(T[3])-dim(union_span([T[4],Z[3]]))
        assert ker>=0 and coker>=0 and loss==coker-ker
        signs[loss]+=1
    assert min(signs)<0<max(signs)
    print("F2^3, signed boundary comparisons",sum(signs.values()),sorted(signs.items()))

E=(0,1,2)
rows=tuple(permutations(E,2))

def check_letters():
    # Direct rank test on all labelled triples of subspaces, including zeros.
    spaces=subspaces(3)
    equal=0
    for cols in product(spaces,repeat=3):
        t=dim(union_span(cols))
        if not t:
            continue
        ranks=[dim(w) for w in cols]
        m={(e,h):dim(union_span([cols[e],cols[h]]))-ranks[h] for e,h in rows}
        loss=3*t-sum(m.values())
        assert loss>=0
        exact=all(2*r==t for r in ranks) and all(2*a==t for a in m.values())
        assert exact==(loss==0)
        equal+=exact
        big={i for i,r in enumerate(ranks) if 2*r>t}
        assert all(e in big and h not in big for (e,h),a in m.items() if 2*a>t)
        for q in (1,2,3,5):
            assert sum(r**q for r in m.values())*2**(q-1) <= (2**q+1)*t**q
    print("U2,3 triples",len(spaces)**3-1,"positive-cost diagrams, exact",equal)

def solve(A,b):
    C=[list(map(Q,row))+[Q(t)] for row,t in zip(A,b)]
    for i in range(3):
        j=next((j for j in range(i,3) if C[j][i]),None)
        if j is None:
            return
        C[i],C[j]=C[j],C[i]
        C[i]=[x/C[i][i] for x in C[i]]
        for j in range(3):
            if j!=i:
                C[j]=[x-C[j][i]*y for x,y in zip(C[j],C[i])]
    return tuple(c[-1] for c in C)

def cube_test():
    planes=[(tuple(int(i==j) for j in E),b) for i in E for b in (0,1)]
    planes += [(tuple(int(j in p) for j in E),1) for p in combinations(E,2)]
    V=set()
    for triple in combinations(planes,3):
        x=solve(*zip(*triple))
        if x and all(0<=v<=1 for v in x):
            V.add(x)
    assert V==set(product([0,1],repeat=3))|{(Q(1,2),)*3}
    # At q=log_2(3), (1/2)^q = 1/3 exactly.
    power={0:0,1:1,Q(1,2):Q(1,3)}
    vals=Counter(sum(power[min(x[e],1-x[h])] for e,h in rows) for x in V)
    assert max(vals)==2
    print("cube vertices",len(V),"sharp moment values",sorted((int(x),n) for x,n in vals.items()))

def tensor(a,b,width):
    return sum(b<<(i*width) for i in range(a.bit_length()) if a>>i&1)

def vector(word):
    value=1
    for letter in word:
        value=tensor(value,letter+1,2)
    return value

def rank(columns):
    piv={}
    for v in columns:
        while v:
            i=v.bit_length()-1
            if i not in piv:
                piv[i]=v
                break
            v^=piv[i]
    return len(piv)

def forbidden(y,w):
    return next((a==h for a,(e,h) in zip(y,w) if a!=e),False)

def grade_vector(y,anchors):
    m=len(anchors)
    z=1
    for a,b in zip(y,anchors):
        # basis = anchor, its cyclic successor
        z=tensor(z,(1,2,3)[(a-b)%3],2)
    # Project to the last nonzero prefix block, retaining all suffix coordinates.
    width=2**(len(y)-m)
    return vector(y[m:])<<((z.bit_length()-1)*width)

def check_words():
    for n in range(1,5):
        words=list(product(E,repeat=n))
        tests=list(product(rows,repeat=n))
        zeros=[tuple(i for i,y in enumerate(words) if forbidden(y,w)) for w in tests]
        demands=[words.index(tuple(e for e,h in w)) for w in tests]
        for k in range(n+1):
            assignments=list(product(E,repeat=n-k))
            # Check every anchor and every test through n=3. At n=4 use
            # the first anchor and the two other constant anchors per k.
            if n==4:
                assignments=sorted({(i,)*(n-k) for i in E})
            for a in assignments:
                cols=[grade_vector(y,a) for y in words]
                assert rank(cols)==2**n
                hit=0
                for w,z,i in zip(tests,zeros,demands):
                    forbid_cols=[cols[j] for j in z]
                    score=rank([*forbid_cols,cols[i]])-rank(forbid_cols)
                    expected=int(all(c in pair for c,pair in zip(a,w)))
                    assert score==expected
                    hit+=score
                assert Q(hit,len(tests))==Q(2,3)**(n-k)
            print("depth",n,"K",2**k,"flags",len(assignments),"hits",hit,"/",len(tests))

def check_paths():
    # Verify composition by taking actual quotient representatives at each step.
    rng=Random(27122026)
    for test in range(400):
        n=3
        w=[rng.choice(rows) for _ in range(n)]
        cols={y:span(rng.sample(range(32),rng.randrange(3))) for y in product(E,repeat=n)}
        req=tuple(e for e,h in w)
        kill=union_span(c for y,c in cols.items() if forbidden(y,w))
        expected=dim(union_span([kill,cols[req]]))-dim(kill)
        for e,h in w:
            Z=union_span(c for y,c in cols.items() if y[0]==h)
            cols={y[1:]:frozenset(min(v^z for z in Z) for v in c)
                  for y,c in cols.items() if y[0]==e}
        assert dim(cols[()])==expected
    print("ordered quotient paths",test+1)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_cuts()
    check_letters()
    cube_test()
    check_paths()
    check_words()

