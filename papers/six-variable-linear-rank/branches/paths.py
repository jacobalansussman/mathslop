"""The four-term inequality for ordered quotient maps along all chains."""
from model import *
def paths(c):
    def rank(T,L,S,i):
        b=c.build(T,L,True)
        if not S:return b[i]
        D=c.build(T|S,L,True)
        X=c.build(T,L+(S,),True)
        prev={}
        for j in range(i+1):
            k=row((1,X[j]),(-1,prev))
            r=row((1,b[j]),(-1,k))
            prev=row((1,D[j]),(-1,r))
        return r
    for T,L in list(c.seen):
        if len(L)<2:continue
        U=c.top^T^sum(L)
        for B in sub(U):
            for D in sub(U^B):
                for C in [0]+list(sub(U^B^D)):
                    for i in range(len(L)-1):
                        f=row((1,rank(T|B,L,C,i)),(1,rank(T,L,B|C|D,i)),
                             (-1,rank(T,L,B|C,i)),(-1,rank(T|B,L,C|D,i)))
                        c.add(f,('path',T,L,B,C,D,i))
    return c
def ordered(m,omit=False):
    return swap(paths(core(feedback(Cone(m,omit=omit)))))
