from low import logs,D,check_paths
from fractions import Fraction as Q

from math import isqrt,factorial
if not __debug__:raise RuntimeError('Enable assertions')
P=sorted(check_paths.primes_up_to(10**6))
M=10
B=300*M
def shifted(d):
    v=[0]*(B+1)
    v[0]=D
    for q in P:
        if q%3!=1:continue
        b=2
        while (z:=pow(b,(q-1)//3,q))==1:b+=1
        assert z!=q-1-z and (z*z+z+1)%q==0
        m=0
        for t in (z,q-1-z):
            a=pow(4*d*t-3,(q-1)//2,q)
            assert a in (0,1,q-1)
            m+=1 if a==0 else 2 if a==1 else 0
        if (d*d+d+1)%q==0:m-=1
        assert 0<=m<q-3
        if not m:continue
        j=(2*M*logs(q)[1]+D-1)//D
        assert j>0
        den=q-3-m
        for i in range(B,j-1,-1):
            v[i]+=v[i-j]*m//den
    return v
def verify_short():
    v=[0]*501
    v[1]=D
    g=0
    for n in range(1,500):
        if n>1:
            q=next(q for q in P if n%q==0)
            r=2 if q==3 else 3 if q%3==1 else 1
            if n%(q*q):v[n]=r*v[n//q]//(q-r)
        g+=v[n]
        b=23 if n>=10 else 10
        assert 100*D*g>=31*(logs(n+1)[1]+D*b//10)**2
    assert logs(10)[1]*2<5*D and logs(500)[1]*2<13*D
    # The check from 500 through X is in low.py.
def integrate(d):
    v=shifted(d)
    def W(h):
        # h is scaled by 1000
        s=0
        for i,c in enumerate(v):
            z=h-i*(1000//M)
            if z<6000:break
            correction=0 if z>=19000 else 1400 if z>=11000 else 4000
            s+=c*(z-correction)**2
        return s//h**2
    w=W(29000)
    print('d',d,'W(25), W(29), weight sum, scaled by 10^12',W(25000),w,sum(v))
    a=25000
    b=1
    t=55*D//100
    total=0
    for i in range(550):
        gap=W(a//b)
        total+=1+(t*981*D)//(100000*gap)
        t=(t*99020+99999)//100000
        a*=101
        b*=100
    total+=1+t*D//W(a//b)
    net=total-18*D**2//(1000*w)+10000100
    print('Main integral bound, net tail bound, scaled by 10^12',total,net)
    return net
def final():
    verify_short()
    assert (Q(99020,100000)**100*Q(101,100)**99)>1
    assert (Q(99019,100000)**100*Q(101,100)**99)<1
    Y=10**10
    assert logs(Y)[0]>23*D and logs(7)[1]<2*D
    assert logs(50*Y)[1]<27*D and logs(Y)[1]*10<231*D
    assert Q(6,7*isqrt(Y))+Q(1,Y)<=Q(10000100,D)
    assert (4*Q(50,49)/Q(31,100)/Q(99,100)/Q(55,100))**100<25**99
    a=Q(251,10)
    assert Q(4)/Q(31,100)/a**2*(Q(49,50)-2/a)>Q(18,1000)
    assert Q(299,100)**100*646**100>Q(31,100)**100*Q(1845,100)**299
    assert logs(2)[0]*1000>693*D
    S=integrate(3)
    V=integrate(1)
    assert S<191400000000 and V<213200000000
    assert Q(2052818+2*1798158,10**6*2000)+Q(11,10*4000000)<Q(1,100)
    assert Q(213+4560,10**6)+Q(11,10*4000000)<Q(1,100)
    E=Q(1,10**6)
    C3=Q(97,10000)+Q(S,D)+2*E
    C1=Q(289,10000)+Q(V,D)
    answer=(Q(195,100)*C3+Q(95,100)*C1+E)/Q(95,100)+Q(3,2000)
    assert answer<Q(66,100)
    print('Bound on log of Euler product',answer,'< 0.66')
    assert sum(Q(66,100)**i/factorial(i) for i in range(10))+Q(66,100)**10/factorial(10)*2<Q(194,100)
    print('Final comparisons passed.')
if __name__=='__main__':final()
