"""Exact decision for rational strict ranking profiles. Requires SymPy.
Coordinates in increasing order XYZ, XZY, YXZ, YZX, ZXY, ZYX.
"""
from itertools import permutations
import sympy as S

ORD = tuple(''.join(p) for p in permutations('xyz'))
s = S.Symbol('s')

def relabel(p, name):
    idx = dict(zip(ORD,p))
    return tuple(idx[t.translate(str.maketrans('xyz',name))] for t in ORD)

def tests(p):
    """Disjunction of conjunctions. A condition is (polynomial, sign-test)."""
    for name in ORD:
        A,B,D,C,E,F = relabel(p,name)
        # zero-cell test, x y z absent
        U = B+A+D
        yield 'zero-pair '+name, [(U,'=')]
        # j early mass D/U. If D or B vanishes, delete that denominator.
        for h in (False,True):
            for k in (False,True):
                pieces=[(A,'='),(U,'>'),(D,'>' if h else '='),(B,'>' if k else '=')]
                if not h: pieces.append((C,'='))
                if not k: pieces.append((E,'='))
                left = D+C if h else 1
                right = B+E if k else 1
                # 1-v = U*(D+C)/D, 1-w=U*(B+E)/B when present
                if h: pieces.append((D-U*(D+C),'>='))
                if k: pieces.append((B-U*(B+E),'>='))
                guard = (U*left if h else 1)*(U*right if k else 1)-U*(D if h else 1)*(B if k else 1)
                yield 'zero '+name,pieces+[(guard,'>=')]
        yield 'split '+name, [((A+B+E)*(A+D+C)-A,'=')]
        K=B+E+F
        L=K*(C+D+F)-F
        R=K*(A+B+D)-B
        yield 'cycle '+name, [(E,'>'),(L,'>='),(R,'>='),(E-L,'>='),(E-R,'>='),(L*R-D*K*E,'=')]

def sign(x):
    if x==0:return 0
    return 1 if x>0 else -1
def ok(a,op):
    return {'=':a==0,'>':a>0,'>=':a>=0}[op]

def on_segment(conds):
    # Isolate the union of distinct real roots, label each vanishing factor
    # exactly by joint isolation. Test roots as well as all intervening cells.
    polys=[]
    for t,op in conds:
        f=S.Poly(t,s,domain=S.QQ)
        if f.degree()<=0:
            if not ok(sign(f.nth(0)),op):return False
        else:polys.append((f,op))
    if not polys:return True
    roots=S.intervals([f.as_expr() for f,_ in polys],strict=True)
    def sample(x):
        return all(ok(sign(f.eval(x)),op) for f,op in polys)
    was=None
    for (l,h),vanish in roots:
        if was is None:
            if sample(l-1):return True
        elif l>was and sample((l+was)/2):return True
        if all(ok(0 if i in vanish else sign(f.eval(l)),op) for i,(f,op) in enumerate(polys)):return True
        was=h
    return sample(0 if was is None else was+1)

def decide(p):
    p=tuple(map(S.Rational,p))
    if len(p)!=6 or min(p)<0 or sum(p)!=1:raise ValueError('Need six probabilities summing to one')
    if any((a+b+e)*(a+d+c)<a for a,b,d,c,e,f in (relabel(p,t) for t in ORD)):return False,'negative gap'
    for label,conds in tests(p):
        if all(ok(sign(v),op) for v,op in conds):return True,label
    if min(p)==0:return False,'missing order'
    K=sum(p[j] for j in (1,4,5))
    base=(1-K,K,0,0,0,0)
    ray=tuple(b+s*(a-b) for a,b in zip(p,base))
    common=[(s-1,'>=')]+[(q,'>=') for q in ray]
    for label,conds in tests(ray):
        if on_segment(common+conds):return True,'ray to '+label
    return False,'no boundary witness'

if __name__=='__main__':
    import sys
    if len(sys.argv)!=7:raise SystemExit('Run python3 profiles.py 1/4 1/12 1/12 1/4 1/4 1/12')
    print(decide(sys.argv[1:]))
