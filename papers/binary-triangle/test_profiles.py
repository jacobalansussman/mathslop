from profiles import decide,ORD,S
from itertools import combinations
from random import Random
from collections import Counter
def profile(w,m):
    den={c:sum(t for t,a in zip(m,w) if a==c) for c in 'xyz'}
    P=dict.fromkeys(ORD,0)
    for i,j,k in combinations(range(len(w)),3):
        order=w[i]+w[j]+w[k]
        if order in P:P[order]+=m[i]*m[j]*m[k]
    return tuple(S.Rational(z,S.prod(den.values())) for z in P.values())
def mix(t):
    return tuple(t/3 if j in (0,3,4) else (1-t)/3 for j in range(6))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions')
    t=S.Symbol('t')
    poly=t**4-5*t**3+12*t*t-8*t+1
    for q in [S.Rational(i,40) for i in range(41)]+[S.Rational('0.76300774383213'),S.Rational('0.76300774383214')]:
        assert decide(mix(q))[0]==bool(poly.subs(t,max(q,1-q))<=0),q
    print('43 symmetric tests passed including a 1e-14 bracket',flush=True)
    rng=Random(735213);count=Counter()
    for i in range(240):
        w=list('xyz')+rng.choices('xyz',k=rng.randrange(1,21))
        rng.shuffle(w)
        if i%5==0:w=list(('xyz'*5)[:rng.randrange(7,16)])
        m=[rng.randrange(1,41) for _ in w]
        p=profile(w,m)
        good,why=decide(p)
        assert good,(w,m,p,why)
        count[why.split()[0]]+=1
    print('240 generated exact profiles accepted',sorted(count.items()))
