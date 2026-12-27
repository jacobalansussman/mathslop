"""Two-bit comparison on each sign. Uses only rational arithmetic."""
from fractions import Fraction as F
from itertools import product
states=(-1,1)
def check(t):
    law={(a,b,c): (1+t*(a*b+b*c+c*a))/8 for a,b,c in product(states,repeat=3)}
    assert min(law.values())>0 and sum(law.values())==1
    def pair(i,j,a,b):
        return sum(v for x,v in law.items() if x[i]==a and x[j]==b)
    def d(i,j,a,b):return 2*pair(i,j,a,b)-F(1,2)
    for i,j in [(0,1),(1,2),(2,0)]:
        assert sum(d(i,j,a,b)**2 for a,b in product(states,repeat=2))==t*t
        assert sorted(pair(i,j,a,b) for a,b in product(states,repeat=2))==[F(3,16)]*2+[F(5,16)]*2
    tr=sum(d(0,1,a,b)*d(1,2,b,c)*d(2,0,c,a) for a,b,c in law)
    norm=sum(F(1,2)*pair(1,2,b,c)*4*pair(0,1,a,b)*4*pair(2,0,c,a) for a,b,c in law)
    assert norm==1+tr==1+t**3
    # exp(32 times I(A;BC)), using natural logs
    val=F(1)
    for (a,b,c),v in law.items():
        assert (32*v).denominator==1
        val*=(2*v/pair(1,2,b,c))**int(32*v)
    print('t',t,'closed product',norm,'exp(32 I)',val)
    return val
if __name__=='__main__':
    assert check(-F(1,4))>check(F(1,4))
    print('PASS pair spectra and energies agree but endpoint information differs')
