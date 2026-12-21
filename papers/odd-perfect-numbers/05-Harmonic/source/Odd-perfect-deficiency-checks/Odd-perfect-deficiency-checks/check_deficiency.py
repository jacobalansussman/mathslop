"""Finite checks for the deficient divisor proposition. Python 3.9+."""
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
    from math import prod,gcd
    Q0=sorted(check_paths.primes_up_to(10**6))
    small=prod(q for q in Q0 if q<=1000 and q%3==1)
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
    for residue,bottom in [(1,10**6),(5,1000)]:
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
                if p>=10**6 or gcd(check_paths.F(check_paths.F(p)),small)==1:
                    n+=1
                    v+=1+(D-1)//(p-1)
                j=ok.find(b'\x01',j+1)
            P+=6*size
        assert Y<P<=Y+6
        print('Residue, survivors, upper bound / 10^12',residue,n,v,flush=True)
        assert v<=(31000000000 if residue==1 else 50000000000)

# Log enclosure using 2 atanh(z), z<=1/3.
def mant(a,b):
    z=Q(a-b,a+b)
    assert 0<=z<=Q(1,3)
    return int(2*D*sum(z**i/i for i in range(1,31,2)))

M=4096
tab=[mant(M+h,M) for h in range(M+1)]
assert Q(2*D,31*3**31)/(1-Q(1,9))<1

def logs(n):
    k=n.bit_length()-1
    h=(n*M>>k)-M
    return k*tab[M]+tab[h],k*(tab[M]+2)+tab[h+1]+2

def sieve_check():
    f=array('I',[0])*(X+1)
    for p in range(2,isqrt(X)+1):
        if not f[p]:
            for j in range(p*p,X+1,p):
                if not f[j]:f[j]=p
    w=array('Q',[0])*(X+1)
    w[1]=G=D
    B=I=gap=0
    for n in range(2,X+1):
        p=f[n] or n
        rho=2 if p==3 else 3 if p%3==1 else 1
        if n==p:
            lo,hi=logs(n)
            gap=max(gap,199*hi-100*B)
            B+=rho*lo//p
        if n>4000 and (n%8==0 or n==X):
            # At n=4008, G(4007) would not cover [4000,4007].
            # Use saved G(n-8) instead.
            assert 100*saved*D>=31*(logs(n)[1]+3*D)**2,(n,saved/D)
        d=n//p
        if d%p:w[n]=rho*w[d]//(p-rho)
        r=2*n-1
        I+=2*G//r+2*G//(3*r**3)
        G+=w[n]
        if n%8==0:saved=G
    gap=max(gap,199*logs(X)[1]-100*B+2*D)
    print('B gap, lower integral',Q(gap,100*D),Q(I,D),flush=True)
    assert gap<=324*D and I>=646*D
    assert logs(X)[1]*100<1521*D
    assert (Q(299,100)*646/Q(31,100))**100>Q(1845,100)**299

def final():
    assert Q(2052818+2*1798158,10**6*2000)+Q(11,10*X)<Q(1,100)
    assert Q(213+4560,10**6)+Q(11,10*X)<Q(1,100)
    assert 7*4000<=isqrt(Y)
    assert logs(Y)[0]>23*D and logs(7)[1]<2*D
    assert Q(6,7*isqrt(Y))<Q(1,100000)
    K=Q(4)*Q(50,49)/Q(31,100)
    assert (K/Q(99,100)/Q(55,100))**100 < 25**99
    assert logs(50*Y)[1]*100<2694*D and logs(Y)[1]*10<231*D
    assert (K/Q(99,100)/Q(475,1000))**100>Q(2894,100)**99
    a=Q(251,10)
    assert Q(4)/Q(31,100)/a**2*(Q(49,50)-2/a)>Q(18,1000)
    err=Q(1,100000)+Q(1,Y)
    core=Q(31+550-18,1000)+err
    extra=Q(50+550-475-18+20,1000)+err
    assert core<Q(564,1000) and core+extra<Q(691,1000)
    assert 3**2<10 and 12*400*10**9==4800*10**9
    print('Log bounds',core,extra,core+extra)
    assert tab[M]*1000>693*D
    print('Final comparisons passed')
if __name__=='__main__':
    check_paths.main()
    low_primes()
    sieve_check()
    final()
