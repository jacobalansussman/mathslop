"""Rank discovery with no ceiling and a checker returning a wrong prediction.

The learner receives a membership callback and a counterexample callback.
The provided exact comparison routine is for laboratory use by the teacher.
"""
from itertools import product
from structure import check,reduce_vectors,Program


def join(table,b,x,y):
    z=0
    for (c,i,j),v in table.items():
        if b==c and (x>>i)&(y>>j)&1:
            z^=v
    return z


def compare(P,Q):
    """Return a distinguishing input or None. No truth table enumeration."""
    H=1+len(P.widths)
    check(P.height==Q.height==1 and len(Q.widths)==H-1)
    gen=[(a,P.inputs[a],Q.inputs[a]) for a in '01']
    for h in range(2,H+1):
        k=P.widths[h-2]
        choose,_=reduce_vectors(x | y<<k for w,x,y in gen)
        basis=[gen[i] for i in choose]
        gen=[(b+u+v,join(P.layers[h],b,x,y),join(Q.layers[h],b,z,t))
             for b,(u,x,z),(v,y,t) in product('01',basis,basis)]
    return next((w for w,x,y in gen if x!=y),None)


def dual(rows):
    """Binary inverse in the row convention."""
    A=rows.copy()
    I=[1<<i for i in range(len(A))]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A)) if A[j]>>i&1)
        for X in (A,I):
            X[i],X[j]=X[j],X[i]
        for j in range(len(A)):
            if j!=i and A[j]>>i&1:
                A[j]^=A[i]
                I[j]^=I[i]
    return I


def multiply(v,rows):
    x=0
    while v:
        i=(v&-v).bit_length()-1
        x^=rows[i]
        v &= v-1
    return x


def discover(H,read,challenge):
    check(H>=2)
    U=[[] for _ in range(H)]
    V=[[] for _ in range(H)]
    inv=[[] for _ in range(H)]
    cache={}
    trace=[]

    def ask(w):
        if w not in cache:
            cache[w]=read(w)
        return cache[w]

    # A context is a prefix, a suffix and a bit number. Inserting a block
    # recovers a full preorder word with that block at the specified site.
    def cell(w,test):
        l,r,j=test
        return (ask(l+w+r)>>j)&1

    def row(h,w):
        return sum(cell(w,v)<<j for j,v in enumerate(V[h]))

    def coord(h,w):
        return ask(w) if h==H else multiply(row(h,w),inv[h])

    def build():
        tables={}
        for h in range(2,H+1):
            B=U[h-1]
            tables[h]={(b,i,j):coord(h,b+B[i]+B[j])
                       for b,i,j in product('01',range(len(B)),range(len(B)))}
        return Program(1,{b:coord(1,b) for b in '01'},
                       tuple(map(len,U[1:])),tables)

    def enlarge(h,w,test):
        U[h].append(w)
        V[h].append(test)
        inv[h]=dual([row(h,u) for u in U[h]])
        trace.append(dict(height=h,new_rank=len(U[h]),queries=len(cache),
                          pivot=w,test=list(test)))

    def correct(h,w):
        # Invariant: the interpolated local coordinates on w differ from
        # the coordinates obtained by running the hypothesis on w.
        check(h>=2)
        b=w[0]
        mid=len(w)//2+1
        x,y=w[1:mid],w[mid:]
        child=h-1
        a,c=coord(child,x),coord(child,y)
        fitted=join(model.layers[h],b,a,c)
        diff=coord(h,w)^fitted
        if not diff:
            # At least one child prediction is wrong.
            z=Program(1,model.inputs,model.widths[:child-1],model.layers)
            return correct(child,x if z.run(x)!=a else y)

        if h==H:
            above=('','', (diff&-diff).bit_length()-1)
        else:
            residual=multiply(diff,[row(h,u) for u in U[h]])
            above=V[h][(residual&-residual).bit_length()-1]
        L,R,j=above
        B=U[child]
        test=(L+b,y+R,j)
        if cell(x,test)!=sum(cell(u,test) for i,u in enumerate(B) if a>>i&1)%2:
            return enlarge(child,x,test)
        for i,u in enumerate(B):
            if a>>i&1:
                test=(L+b+u,R,j)
                if cell(y,test)!=sum(cell(v,test) for t,v in enumerate(B) if c>>t&1)%2:
                    return enlarge(child,y,test)
        raise ArithmeticError('unexplained counterexample')

    while True:
        model=build()
        w=challenge(model)
        if w is None:
            return model,dict(membership=len(cache),failures=len(trace),trace=trace)
        check(len(w)==(1<<H)-1 and ask(w)!=model.run(w),'invalid counterexample')
        correct(H,w)
