"""Finite checks for the closure gap. Python 3.9+."""
from array import array
from fractions import Fraction as Q
from math import isqrt
import check_paths
if not __debug__:
    raise RuntimeError("Run without -O")
Y=10**10
X=4*10**6
D=10**12

def low_primes():

    Q0=sorted(check_paths.primes_up_to(10**6))

    rows=[]
    for q in Q0:
        if q<=3:continue
        inv=pow(6,-1,q)
        rows.append((q,0,inv))
        if q%3==1:
            for b in range(2,q):
                r=pow(b,(q-1)//3,q)
                if r!=1:break
            assert r*(r+1)%q==q-1 and r!=q-1-r
            rows.extend([(q,r,inv),(q,q-1-r,inv)])
    for residue,bottom in [(1,10**6)]:
        n=v=0
        P=bottom+1+(residue-bottom-1)%6
        assert bottom<P<=bottom+6 and P%6==residue
        while P<=Y:
            size=min(50000000,(Y-P)//6+1)
            ok=bytearray([1])*size
            for q,a,inv in rows:
                j=(a-P)*inv%q
                assert (P+6*j)%q==a
                if P+6*j==q:j+=q
                if j<size:ok[j::q]=bytes((size-1-j)//q+1)
            j=ok.find(b'\x01')
            while j>=0:
                p=P+6*j
                if p>=10**6:
                    n+=1
                    v+=1+(D-1)//(p-1)
                j=ok.find(b'\x01',j+1)
            P+=6*size
        assert Y<P<=Y+6
        print('Residue, survivors, upper bound / 10^12',residue,n,v,flush=True)
        assert v<=(31000000000 if residue==1 else 50000000000)


if __name__=="__main__": low_primes()
