"""Exhaust the stabilizer rank assertions in Note 12 through five traces."""
import json

def require(x):
    if not x:raise ArithmeticError("failed")

def subspaces(n):
    # Extend canonical reduced binary bases one column at a time.
    if not n:
        yield ()
        return
    top=1<<(n-1)
    for basis in subspaces(n-1):
        yield basis+(top,)
        for flags in range(1<<len(basis)):
            yield tuple(v|(top if flags>>i&1 else 0) for i,v in enumerate(basis))

def test(n):
    full=(1<<n)-1
    count=0
    spaces=set()
    for basis in subspaces(n):
        L={0}
        for v in basis:L|={v^a for a in L}
        key=frozenset(L)
        require(key not in spaces)
        spaces.add(key)
        piv=sum(v&-v for v in basis)
        require(len({l&piv for l in L})==len(L)==1<<piv.bit_count())
        units=sum(1<<i for i in range(n) if (1<<i) in L)
        require(units&piv==units)
        ranks=[len({v&mask for v in L}).bit_length()-1 for mask in range(1<<n)]
        for I in range(1<<n):
            for K in range(1<<n):
                F=full^(I|K)
                if F&units!=F:continue
                require(ranks[I|K]==piv.bit_count()-F.bit_count())
                require(ranks[I]>=(piv&I).bit_count())
                require(ranks[K]>=(piv&K).bit_count())
                count+=1
    require(len(spaces)==[1,2,5,16,67,374][n])
    return dict(n=n,subspaces=len(spaces),admissible_patterns=count)
if __name__=='__main__':
    print(json.dumps([test(n) for n in range(1,6)],indent=2))
