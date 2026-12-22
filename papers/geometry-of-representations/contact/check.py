"""Finite checks and illustrations for How a Compatibility Cost Vanishes. Python 3.11+."""
import json
from decimal import Decimal as Q, getcontext
from itertools import product, permutations, combinations

getcontext().prec = 70
def test(x):
    if not x:
        raise ArithmeticError("identity failed")

def close(a,b):
    test(abs(a-b) < Q("1e-55"))

def log(x):
    return Q(x).ln()/Q(2).ln()

def entropy(v):
    return -sum(x*log(x) for x in v if x)

def h(v):
    return entropy([v,1-v])

def contact(x):
    return -x*log(x)

def display(x):
    return format(x,'.11f')


def polynomial():
    # Exponents of c, s, t. Every summand is a product of six linear forms.
    ones = [(1,0,0),(0,1,0),(0,0,1)]
    a,b,c = ones,ones[::2],ones[:1]
    table={}
    def add(coefficient,forms):
        for picks in product(*forms):
            k=tuple(map(sum,zip(*picks)))
            table[k]=table.get(k,0)+coefficient
    for x in [a,b,c]:
        add(2, [x]*6)
    for x,y in combinations([a,b,c],2):
        add(16,[x]*3+[y]*3)
    for x,y in permutations([a,b,c],2):
        add(-9,[x]*4+[y]*2)
    out=[]
    for i in range(7):
        row=[table.get((i,j,6-i-j),0) for j in range(6-i,-1,-1)]
        test(min(row)>=0)
        if any(row):
            out.append([i,row])
    test(len(out)==3)
    return out


def classify():
    # Exact integer comparison of rectangle products for equal weights.
    counts=dict(rectangle=0,isolated=0,attached=0)
    indices=range(3)
    sets=[{i for i in indices if mask>>i&1} for mask in range(1,8)]
    for mask in range(1,512):
        edges={(i,j) for i,j in product(indices,repeat=2) if (mask>>(3*i+j))&1}
        rects=[(A,B) for A,B in product(sets,repeat=2) if set(product(A,B))<=edges]
        best=max(len(A)*len(B) for A,B in rects)
        if best==len(edges):
            counts['rectangle']+=1
            continue
        touch=any(any((i in A)!=(j in B) for i,j in edges)
                  for A,B in rects if len(A)*len(B)==best)
        counts['attached' if touch else 'isolated']+=1
    test(sum(counts.values())==511 and counts['rectangle']==49)
    return counts


def face_checks():
    n=0
    for q in range(3,33):
        pts=[(log(j),log(q-j)) for j in range(1,q)]
        for j in range(1,q-1):
            a=log(q-j)-log(q-j-1)
            b=log(j+1)-log(j)
            # A corner through (log j, log (q-j)) has a steeper normal in y.
            for v in [b]+([log(j)-log(j-1)] if j>=2 else []):
                levels=[a*x+v*y for x,y in pts]
                opt=[r for r,t in enumerate(levels,1) if max(levels)-t<Q("1e-55")]
                test(opt==([j,j+1] if v==b else [j]))
                ratios=[]
                for i in opt:
                    k=q-i
                    if k>1:
                        ratios.append(a/(log(k)-log(k-1)))
                    if i>1:
                        ratios.append(v/(log(i)-log(i-1)))
                close(max(ratios),Q(1))
                n+=1
    return n


L=log(3)
J=L-1
eta=J/L
colors=range(3)
pairs=list(permutations(colors,2))

def info(p):
    test(min(p.values())>=0 and set(p)<=set(pairs))
    close(sum(p.values()),Q(1))
    x=entropy([sum(t for (a,_),t in p.items() if a==i) for i in colors])
    y=entropy([sum(t for (_,b),t in p.items() if b==j) for j in colors])
    z=entropy(list(p.values()))
    return (x,y,x+y-z,1-z+x,1-z+y,L+1-z)

def example(n):
    s=Q(2)**(-n)
    # A 1 by 2 rectangle enlarged on the singleton side.
    u={(i,j):(Q(0) if j==0 else (1-s)/2 if i==0 else s/2) for i,j in pairs}
    x,y,c,a,b,m=info(u)
    close(c,s)
    close(x,h(s)+s)
    close(y,1)
    d=h(s)+s
    close(max(c, (1+d)/2-(x+y)/2+c),s)
    # The side adjacent to the x branch, with x held at 1.
    r=Q(1)/4
    v={(i,j):((1-s)/2 if i==0 else s*r/2 if j==0 else s*(1-r)/2) for i,j in pairs}
    x,y,c,a,b,m=info(v)
    close(a,s*(J-L*r))
    close(y,h(s*r)+1-s*r)
    lam=1/m
    gap=lam*a
    yy=lam*(L-y)
    test(eta<yy<J and 0<lam<1)
    close(max(Q(1)+gap, yy+lam*b, 1+yy-J+lam*c+(1-lam)*J)-1,gap)
    # A balanced perturbation near the uninformative law.
    f=(1,0,-1)
    w={(i,j):(1+s*(f[i]-f[j]))/6 for i,j in pairs}
    x,y,c,a,b,m=info(w)
    t=L-x
    close(x,y)
    close(a,b)
    close(t,a-c+J)
    test(t<J and a>=t/3-Q('1e-55'))
    return dict(n=n,face_ratio=display(d/contact(s)),side_ratio=display(L*(yy-eta)/contact(gap)),
                tip_ratio=display(a/t))

if __name__=='__main__':
    print(json.dumps(dict(polynomial=polynomial(),graphs=classify(),normals=face_checks(),
                          examples=[example(n) for n in [5,10,20,30,40]]),indent=2))
