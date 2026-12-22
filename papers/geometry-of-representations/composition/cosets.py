"""Exhaustive subgroup check for the additive group Z/4 x Z/2."""
from itertools import product
from compose import require


def group_test():
    # Low two bits store the mod-4 coordinate. High bit is the mod-2 coordinate.
    add = lambda x,y: ((x+y) & 3) | ((x^y) & 4)
    def plus(u,v):
        return frozenset(add(x,y) for x in u for y in v)
    log = lambda s: len(s).bit_length()-1
    subs = [frozenset(i for i in range(8) if code>>i&1) for code in range(1,256,2)]
    subs = [s for s in subs if plus(s,s)==s]
    require(len(subs)==8)
    tested=0
    for H in product(subs,repeat=3):
        for rates in product(range(4),repeat=2):
            states=[None,None,H[2]]
            for i in (1,0):
                J=H[i]&states[i+1]
                F=H[i]
                chain=[J,F]
                for h in reversed(range(i)):
                    F=F&H[h]
                    chain.append(plus(F,J))
                target=min(len(H[i]),len(J)*2**rates[i])
                L=next(s for s in subs if len(s)==target and J<=s<=H[i]
                       and all(s<=t or t<=s for t in chain))
                states[i]=L
                require(len(L)//len(L&states[i+1])<=2**rates[i])
                F=H[i]
                best=0
                for j in range(i+1,3):
                    F=F&H[j]
                    best=max(best,log(H[i])-log(F)-sum(rates[i:j]))
                require(log(H[i])-log(L)==best)
            tested+=1
    return dict(subgroups=len(subs),schedules=tested)
