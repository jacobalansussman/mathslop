"""Check that the concrete elimination with its distinguished X gives invariant decisions."""
from profiles import decide,relabel,ORD,S
from random import Random
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    rng=Random(591379)
    results=[]
    for _ in range(30):
        p=[rng.randint(0,18) for j in range(6)]
        p=[S.Rational(x,sum(p)) for x in p]
        # Increase the share of the ordering with a fixed parity on selected trials.
        if _%2:
            a=S.Rational(4+_%6,10)
            p=[(1-a)*x+(a/3 if i in (0,3,4) else 0) for i,x in enumerate(p)]
        r=[decide(relabel(q,t))[0] for q in (p,p[::-1]) for t in ORD]
        assert len(set(r))==1,(p,r)
        results.append(r[0])
    assert 0<sum(results)<len(results)
    print('360 relabeling and reversal decisions agree in 30 groups.',sum(results),'accepted groups.')
