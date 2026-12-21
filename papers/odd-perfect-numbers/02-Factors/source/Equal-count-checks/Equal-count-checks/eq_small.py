"""Small witnesses for the equality argument. No external dependencies."""
from math import isqrt
from fractions import Fraction as Q
def prime(r):
    return r>1 and all(r%d for d in range(2,isqrt(r)+1))
def F(r):return r*r+r+1
def G(r):return r*r*F(r)+r+1
table=[
 (17,1051,43),
 (41,1445413861,990151),
 (59,5,19),
 (71,11,8715961),
 (89,5,13),
 (101,30241,5827),
 (131,384481,13),
 (167,31,13),
 (173,31,19),
 (293,211,31),
 (383,11,7210204801),
 (677,696811,13)]
if __name__=='__main__':
    assert __debug__
    assert [p for p in range(7,701) if p%3==2 and prime(p) and prime(F(p))]==[v[0] for v in table]
    for p,t,r in table:
        h=F(p)
        assert (h+1)//2<p*p
        assert prime(t) and G(h)%t==0 and (t<p or t%3!=2)
        assert prime(r) and F(h)//3%r==0 and r!=3
        assert 3*r*r<p**4 or r==F(h)//3 and r%5==1
        print(p,h,t,r)
    print("Small witnesses passed.")
    P=(Q(55,1000)+Q(177,1000)+Q(1,701)+Q(320*150**3,360000000000))/(1-Q(12,150))
    L=P+Q(21,6*695)+Q(1,700)
    assert P<Q(258,1000) and L<Q(265,1000)<Q(2,7)
    print("Algebraic comparisons passed. The log upper bound is below 0.265 if the input bounds hold.")
