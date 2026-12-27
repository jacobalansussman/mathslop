from paths import *
from fork import rho,add_forks
def meeting(c):
    # Incoming images at a contraction, then project along another branch
    for T,L in list(c.seen):
        k=len(L)
        if k!=2:continue
        U=c.top^T^sum(L)
        for p in sub(U):
            for q in sub(U^p):
                m=T|p|q
                for r in sub(U^p^q):
                    # dim M - b_2 - rank(X) - rank(Y onward) + rank(X onward)
                    f=row((1,rho(c,L,m,m)),(-1,c.build(T,L+(p,q),True)[2]),
                          (-1,rho(c,L,T|p,m)),(-1,rho(c,L,T|q,m|r)),(1,rho(c,L,T|p,m|r)))
                    c.add(f,('meet',T,L,p,q,r))
    return c
def first(mode):
    return swap(meeting(paths(core(feedback(Cone(mode))))))
def quotient(c,A,B,E,C,F,D,H):
    def q(S):
        f=row((1,c.h[A|S]),(-1,c.h[A]))
        if S&(B|E):
            return row((1,f),(-1,c.build(A,(B,E),True)[0]))
        return row((1,f),(-1,c.build(A,(B,E,S),True)[0]))
    return row(*[(v,q(s)) for v,s in [(-1,C),(-1,F),(1,C|F),(1,C|D),(1,C|H),(1,F|D),(1,F|H),(-1,D|H),(-1,C|F|D),(-1,C|F|H)]])
def special(c,all=False):
    co=rev(c)
    for A,B,E,C,F,D in (permutations([1,2,4,8,16,32]) if all else [(1,2,16,4,32,8)]):
        u=quotient(c,A,B,E,C,F,D,B)
        if all:c.add(u,('direct',A,B,E,C,F,D))
        c.add(row(*[(v,co[i])for i,v in u.items()]),('second',A,B,E,C,F,D))
    return c
def T1():
    return add_forks(first('C'))
