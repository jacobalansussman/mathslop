"""Independent direct enumeration for roots below 2^20, no inverse pruning."""
from math import gcd, isqrt

def direct():
    n = 1 << 20
    spf = list(range(n))
    for p in range(3,isqrt(n)+1,2):
        if spf[p] == p:
            for m in range(p*p,n,2*p):
                if spf[m]==m:
                    spf[m]=p
    for r in range(3,n,2):
        x,s=r,1
        while x>1:
            p=spf[x]
            y=1
            while x%p==0:
                x//=p
                y*=p*p
            s*=(p*y-1)//(p-1)
        y=r*r
        d=2*y-s
        if d>0 and y%d==0:
            yield y,s,y//d

if __name__=='__main__':
    hits=list(direct())
    assert hits==[(9018009,18035199,11011)]
    y,s,D=hits[0]
    A=2*D-1
    assert gcd(y,A)==1 and s*D==A*y
    assert A==19**2*61
    assert (1+19+19**2)*(1+61)==23622>2*D
    print("Direct odd roots 3 through 1048575:",hits)
