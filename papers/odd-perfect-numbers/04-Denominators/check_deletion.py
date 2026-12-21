"""Exact finite checks for Odd-perfect-minimum-deletion.md. Python 3.9+."""
from math import isqrt
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def check_prefix(K, depth, target, omit_15):
    counts = [0]*(depth+1)
    best = [0]*(target+1)
    def visit(P,A,B):
        j=len(P)
        best[j]=max(best[j],A)
        assert A < 10**46 and A!=2*B
        if A>2*B:
            return
        counts[j]+=1
        first=P[-1]+2 if P else 3
        cap=(K-j)*2*B//(2*B-A)
        if j==depth:
            # The first further step uses the actual gap. After that
            # 2B/(2B-A) = 1+A/(2B-A) <= 1+A at each proper prefix.
            bound=A*cap
            for h in range(j+1,target+1):
                best[h]=max(best[h],bound)
                assert bound<10**46
                if h<target:
                    bound*=(K-h)*(1+bound)
            return
        for p in range(first,cap+1,2):
            if omit_15 and p==5 and 3 in P:continue
            if prime(p):visit(P+(p,),A*p,B*(p-1))
    visit((),1,1)
    print('K, depth, target, omit multiples of 15',K,depth,target,omit_15)
    print('Prefixes below 2',counts)
    print('Upper bounds on products',best)
    return best

if __name__=='__main__':
    check_prefix(16,4,7,False)
    check_prefix(10,5,8,True)
    assert 3**7<100*2**7
    assert 8*10**46 < 3*10**58
    # Assuming H <= 10^22 x^7, x > 10^58 from 10^374 < 10^22 x^6.
    assert 374>22+6*58
    # For k >= 17
    assert 58>2*22
    # For k >= 11 or k=10 with 15 not dividing N, H A / x^7
    # is at least the fourth root of N / (2 x^9), and at least sqrt(x).
    assert 10**1500>2*10**(9*136+4*(46+22))
    # k=10, 15 divides N. H A / x^7 >= (N/(2 x^10))^(1/4).
    assert 10**1500>2*10**(10*122+4*(46+22))
    assert 4*(114+24*122)+1<=100*122
    assert (100*122)**50<10**(2*122) and 123**50<100*122**50
    assert 10**(3*122)>3**5*10**(5*(46+22))
    # Optional tail certificate corollary
    assert 214638251297560*460000 < 10**20
    print('All arithmetic checks passed.')
